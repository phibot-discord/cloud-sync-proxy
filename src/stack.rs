//! One tunnel's end of the network: a small TCP/IP stack that answers at two addresses and
//! nowhere else. 10.0.0.53 is the resolver (see dns.rs); 10.0.0.80 takes TLS on port 443 (see
//! mitm.rs). A packet for anywhere else is dropped, so a tunnel is of no use as a VPN.
//!
//! Each tunnel has a stack of its own, which is why every device can be given the same address
//! inside its tunnel.

use std::collections::{HashMap, VecDeque};
use std::net::SocketAddr;
use std::pin::Pin;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::task::{Context, Poll, Waker};
use std::time::Duration;

use bytes::{Buf, Bytes, BytesMut};
use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{Device, DeviceCapabilities, Medium, RxToken, TxToken};
use smoltcp::socket::tcp;
use smoltcp::time::Instant;
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr, IpListenEndpoint, Ipv4Address};
use tokio::io::{AsyncRead, AsyncWrite, ReadBuf};
use tokio::sync::{mpsc, Semaphore};
use tokio_rustls::TlsAcceptor;

use crate::{dns, mitm, wg, RELAY, RESOLVER};

/// What every tunnel's stack needs.
pub struct Shared {
    pub tls: TlsAcceptor,
    pub upstream: Arc<mitm::Upstream>,
    pub resolver: SocketAddr,
    pub dns_slots: Arc<Semaphore>,
}

/// Small enough for any path a tunnel may take.
const MTU: usize = 1280;
const MAX_CONNECTIONS: usize = 24;
const MAX_DNS_IN_FLIGHT: usize = 16;
/// What one connection may have waiting to go back to the phone (enforced with backpressure).
const MAX_WAITING: usize = 512 * 1024;
/// Idle established connections are reaped after this long without traffic.
const CONN_IDLE: Duration = Duration::from_secs(120);
/// A stack with nothing to do is put away; the next packet makes a new one.
const IDLE: Duration = Duration::from_secs(300);

#[derive(Default)]
struct Queue {
    rx: VecDeque<Vec<u8>>,
    tx: VecDeque<Vec<u8>>,
}

struct Rx(Vec<u8>);
struct Tx<'a>(&'a mut VecDeque<Vec<u8>>);

impl RxToken for Rx {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(mut self, f: F) -> R {
        f(&mut self.0)
    }
}

impl TxToken for Tx<'_> {
    fn consume<R, F: FnOnce(&mut [u8]) -> R>(self, len: usize, f: F) -> R {
        let mut packet = vec![0; len];
        let result = f(&mut packet);
        self.0.push_back(packet);
        result
    }
}

impl Device for Queue {
    type RxToken<'a> = Rx;
    type TxToken<'a> = Tx<'a>;

    fn receive(&mut self, _: Instant) -> Option<(Rx, Tx<'_>)> {
        let packet = self.rx.pop_front()?;
        Some((Rx(packet), Tx(&mut self.tx)))
    }

    fn transmit(&mut self, _: Instant) -> Option<Tx<'_>> {
        Some(Tx(&mut self.tx))
    }

    fn capabilities(&self) -> DeviceCapabilities {
        let mut caps = DeviceCapabilities::default();
        caps.medium = Medium::Ip;
        caps.max_transmission_unit = MTU;
        caps
    }
}

enum FromApp {
    Data(u64, Bytes),
    Done(u64),
}

#[derive(Default)]
struct OutgoingGate {
    queued: AtomicUsize,
    closed: AtomicBool,
    waker: Mutex<Option<Waker>>,
}

impl OutgoingGate {
    fn wake(&self) {
        if let Ok(mut slot) = self.waker.lock() {
            if let Some(w) = slot.take() {
                w.wake();
            }
        }
    }

    fn release_bytes(&self, n: usize) {
        self.queued.fetch_sub(n, Ordering::AcqRel);
        self.wake();
    }

    fn close(&self) {
        self.closed.store(true, Ordering::Release);
        self.wake();
    }
}

/// A connection as its handler sees it: bytes from the phone to read, bytes for it to write.
pub struct Stream {
    id: u64,
    incoming: mpsc::Receiver<Bytes>,
    current: Bytes,
    outgoing: mpsc::UnboundedSender<FromApp>,
    gate: Arc<OutgoingGate>,
    done: bool,
}

impl AsyncRead for Stream {
    fn poll_read(
        mut self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        buf: &mut ReadBuf<'_>,
    ) -> Poll<std::io::Result<()>> {
        if self.current.is_empty() {
            match self.incoming.poll_recv(cx) {
                Poll::Ready(Some(bytes)) => self.current = bytes,
                Poll::Ready(None) => return Poll::Ready(Ok(())), // the phone has finished sending
                Poll::Pending => return Poll::Pending,
            }
        }
        let n = buf.remaining().min(self.current.len());
        buf.put_slice(&self.current.split_to(n));
        Poll::Ready(Ok(()))
    }
}

impl AsyncWrite for Stream {
    fn poll_write(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        data: &[u8],
    ) -> Poll<std::io::Result<usize>> {
        if data.is_empty() {
            return Poll::Ready(Ok(0));
        }
        if self.gate.closed.load(Ordering::Acquire) {
            return Poll::Ready(Err(std::io::ErrorKind::BrokenPipe.into()));
        }
        let mut queued = self.gate.queued.load(Ordering::Acquire);
        if queued >= MAX_WAITING {
            if let Ok(mut slot) = self.gate.waker.lock() {
                *slot = Some(cx.waker().clone());
            }
            if self.gate.closed.load(Ordering::Acquire) {
                return Poll::Ready(Err(std::io::ErrorKind::BrokenPipe.into()));
            }
            queued = self.gate.queued.load(Ordering::Acquire);
            if queued >= MAX_WAITING {
                return Poll::Pending;
            }
        }
        let room = MAX_WAITING.saturating_sub(queued).clamp(1, 64 * 1024);
        let take = data.len().min(room);
        self.gate.queued.fetch_add(take, Ordering::AcqRel);
        match self
            .outgoing
            .send(FromApp::Data(self.id, Bytes::copy_from_slice(&data[..take])))
        {
            Ok(()) => Poll::Ready(Ok(take)),
            Err(_) => {
                self.gate.queued.fetch_sub(take, Ordering::AcqRel);
                Poll::Ready(Err(std::io::ErrorKind::BrokenPipe.into()))
            }
        }
    }

    fn poll_flush(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        Poll::Ready(Ok(()))
    }

    fn poll_shutdown(mut self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<std::io::Result<()>> {
        if !self.done {
            self.done = true;
            let _ = self.outgoing.send(FromApp::Done(self.id));
        }
        Poll::Ready(Ok(()))
    }
}

impl Drop for Stream {
    fn drop(&mut self) {
        if !self.done {
            let _ = self.outgoing.send(FromApp::Done(self.id));
        }
    }
}

struct Connection {
    id: u64,
    handle: SocketHandle,
    /// To the handler; None before the connection is up and after the phone has finished sending.
    to_app: Option<mpsc::Sender<Bytes>>,
    /// From the handler, not yet taken by the socket.
    waiting: BytesMut,
    gate: Arc<OutgoingGate>,
    started: bool,
    app_done: bool,
    opened: std::time::Instant,
    last_activity: std::time::Instant,
}

fn valid_client_ip(from: [u8; 4]) -> bool {
    from[0] != 0
        && from[0] < 224
        && from != [255, 255, 255, 255]
        && from != RELAY
        && from != RESOLVER
}

enum Inbound {
    Dns {
        from: [u8; 4],
        port: u16,
        query: Vec<u8>,
    },
    Tcp {
        opening: bool,
    },
}

/// What an IPv4 packet from the tunnel is, when it is something this end answers.
fn classify(packet: &[u8]) -> Option<Inbound> {
    if packet.len() < 20 || packet[0] >> 4 != 4 {
        return None;
    }
    let header = (packet[0] & 15) as usize * 4;
    let total = u16::from_be_bytes([packet[2], packet[3]]) as usize;
    let fragment = u16::from_be_bytes([packet[6], packet[7]]) & 0x3fff != 0;
    if header < 20 || total > packet.len() || total < header + 8 || fragment {
        return None;
    }
    let from = [packet[12], packet[13], packet[14], packet[15]];
    let to = [packet[16], packet[17], packet[18], packet[19]];
    if !valid_client_ip(from) {
        return None;
    }
    let payload = &packet[header..total];
    let port = u16::from_be_bytes([payload[0], payload[1]]);
    let to_port = u16::from_be_bytes([payload[2], payload[3]]);
    match packet[9] {
        17 if to == RESOLVER && to_port == 53 && port != 0 => Some(Inbound::Dns {
            from,
            port,
            query: payload[8..].to_vec(),
        }),
        6 if to == RELAY && to_port == 443 && port != 0 && payload.len() >= 20 => {
            Some(Inbound::Tcp {
                // Pure SYN (SYN set; ACK, RST, FIN all clear).
                opening: payload[13] & 0x17 == 0x02,
            })
        }
        _ => None,
    }
}

fn checksum(parts: &[&[u8]]) -> u16 {
    let mut sum = 0u32;
    for part in parts {
        for pair in part.chunks(2) {
            sum += u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
        }
    }
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// A UDP datagram from the resolver back into the tunnel.
fn udp_packet(to: [u8; 4], to_port: u16, payload: &[u8]) -> Vec<u8> {
    let udp_len = 8 + payload.len();
    let mut packet = vec![0u8; 20 + udp_len];
    packet[0] = 0x45;
    packet[2..4].copy_from_slice(&((20 + udp_len) as u16).to_be_bytes());
    packet[6] = 0x40;
    packet[8] = 64;
    packet[9] = 17;
    packet[12..16].copy_from_slice(&RESOLVER);
    packet[16..20].copy_from_slice(&to);
    let ip_sum = checksum(&[&packet[..20]]);
    packet[10..12].copy_from_slice(&ip_sum.to_be_bytes());
    packet[20..22].copy_from_slice(&53u16.to_be_bytes());
    packet[22..24].copy_from_slice(&to_port.to_be_bytes());
    packet[24..26].copy_from_slice(&(udp_len as u16).to_be_bytes());
    packet[28..].copy_from_slice(payload);
    let pseudo = [
        RESOLVER[0],
        RESOLVER[1],
        RESOLVER[2],
        RESOLVER[3],
        to[0],
        to[1],
        to[2],
        to[3],
        0,
        17,
        (udp_len >> 8) as u8,
        udp_len as u8,
    ];
    let udp_sum = match checksum(&[&pseudo, &packet[20..]]) {
        0 => 0xffff,
        sum => sum,
    };
    packet[26..28].copy_from_slice(&udp_sum.to_be_bytes());
    packet
}

/// Runs one tunnel's stack: IP packets out of the tunnel come in on `packets`, and what this end
/// sends goes to `send`. Ends when the tunnel is closed, or after a while with nothing to do.
pub async fn run(
    peer_key: wg::Key,
    mut packets: mpsc::Receiver<Vec<u8>>,
    send: impl Fn(Vec<u8>) + Send + Sync + 'static,
    shared: Arc<Shared>,
) {
    let send = Arc::new(send);
    let peer_ctx = Arc::new(mitm::PeerContext::new(
        &peer_key,
        shared.upstream.relay_key_hash.as_deref(),
    ));
    let mut device = Queue::default();
    let mut config = Config::new(HardwareAddress::Ip);
    config.random_seed = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(1);
    let mut iface = Interface::new(config, &mut device, Instant::now());
    iface.update_ip_addrs(|addresses| {
        let _ = addresses.push(IpCidr::new(
            IpAddress::v4(RELAY[0], RELAY[1], RELAY[2], RELAY[3]),
            32,
        ));
    });
    let _ = iface
        .routes_mut()
        .add_default_ipv4_route(Ipv4Address::new(10, 0, 0, 1));
    let mut sockets = SocketSet::new(Vec::new());
    let mut connections: HashMap<u64, Connection> = HashMap::new();
    let mut active_listen: Option<u64> = None;
    let (app_tx, mut from_app) = mpsc::unbounded_channel::<FromApp>();
    let mut next_id = 0u64;
    let dns_slots = Arc::new(Semaphore::new(MAX_DNS_IN_FLIGHT));
    let mut last_packet = std::time::Instant::now();

    loop {
        // Move what can move: packets through the stack, bytes between sockets and handlers.
        let mut held_back = false;
        for _ in 0..16 {
            let mut moved = iface.poll(Instant::now(), &mut device, &mut sockets);
            for connection in connections.values_mut() {
                let socket = sockets.get_mut::<tcp::Socket>(connection.handle);
                if active_listen == Some(connection.id) && socket.state() != tcp::State::Listen {
                    active_listen = None;
                }
                if !connection.started
                    && matches!(
                        socket.state(),
                        tcp::State::Established | tcp::State::CloseWait
                    )
                {
                    connection.started = true;
                    connection.last_activity = std::time::Instant::now();
                    let (to_app, incoming) = mpsc::channel(32);
                    connection.to_app = Some(to_app);
                    let stream = Stream {
                        id: connection.id,
                        incoming,
                        current: Bytes::new(),
                        outgoing: app_tx.clone(),
                        gate: connection.gate.clone(),
                        done: false,
                    };
                    tokio::spawn(mitm::serve(
                        stream,
                        shared.tls.clone(),
                        shared.upstream.clone(),
                        peer_ctx.clone(),
                    ));
                }
                let mut handler_gone = false;
                while socket.can_recv() {
                    let Some(to_app) = &connection.to_app else {
                        let _ = socket.recv(|bytes| (bytes.len(), ()));
                        continue;
                    };
                    match to_app.try_reserve() {
                        Ok(slot) => match socket
                            .recv(|bytes| (bytes.len(), Bytes::copy_from_slice(bytes)))
                        {
                            Ok(bytes) if !bytes.is_empty() => {
                                slot.send(bytes);
                                connection.last_activity = std::time::Instant::now();
                                moved = true;
                            }
                            _ => break,
                        },
                        Err(mpsc::error::TrySendError::Full(())) => {
                            held_back = true; // the handler is behind: leave it in the socket, which slows the phone
                            break;
                        }
                        Err(mpsc::error::TrySendError::Closed(())) => {
                            handler_gone = true;
                            break;
                        }
                    }
                }
                if handler_gone {
                    connection.to_app = None; // what else the phone sends is taken and dropped
                    moved = true;
                }
                if connection.started && !socket.may_recv() && !socket.can_recv() {
                    connection.to_app = None;
                }
                while !connection.waiting.is_empty() && socket.can_send() {
                    match socket.send_slice(&connection.waiting) {
                        Ok(n) if n > 0 => {
                            connection.waiting.advance(n);
                            connection.gate.release_bytes(n);
                            connection.last_activity = std::time::Instant::now();
                            moved = true;
                        }
                        _ => break,
                    }
                }
                if connection.app_done && connection.waiting.is_empty() && socket.may_send() {
                    socket.close();
                    moved = true;
                }
            }
            if !moved {
                break;
            }
        }
        connections.retain(|_, connection| {
            let socket = sockets.get_mut::<tcp::Socket>(connection.handle);
            let never_came_up =
                !connection.started && connection.opened.elapsed() > Duration::from_secs(10);
            let stalled = connection.started && connection.last_activity.elapsed() > CONN_IDLE;
            let over = socket.state() == tcp::State::Closed
                || never_came_up
                || stalled
                || connection.waiting.len() > MAX_WAITING;
            if over {
                if active_listen == Some(connection.id) {
                    active_listen = None;
                }
                connection.gate.close();
                connection.to_app = None;
                sockets.remove(connection.handle);
            }
            !over
        });
        while let Some(packet) = device.tx.pop_front() {
            send(packet);
        }

        let wait = if held_back {
            Duration::from_millis(20)
        } else {
            iface
                .poll_delay(Instant::now(), &sockets)
                .map(|d| Duration::from_micros(d.total_micros()))
                .unwrap_or(Duration::from_secs(1))
                .min(Duration::from_secs(1))
        };
        tokio::select! {
            packet = packets.recv() => {
                let Some(packet) = packet else { break };
                last_packet = std::time::Instant::now();
                match classify(&packet) {
                    Some(Inbound::Dns { from, port, query }) => {
                        if let (Ok(local_permit), Ok(global_permit)) = (
                            dns_slots.clone().try_acquire_owned(),
                            shared.dns_slots.clone().try_acquire_owned(),
                        ) {
                            let (send, resolver) = (send.clone(), shared.resolver);
                            tokio::spawn(async move {
                                send(udp_packet(from, port, &dns::answer(query, resolver).await));
                                drop(local_permit);
                                drop(global_permit);
                            });
                        }
                    }
                    Some(Inbound::Tcp { opening }) => {
                        // Keep at most one listening socket waiting for the next SYN so spoofed SYNs cannot exhaust slots.
                        if opening && active_listen.is_none() && connections.len() < MAX_CONNECTIONS {
                            let mut socket = tcp::Socket::new(tcp::SocketBuffer::new(vec![0; 32 * 1024]), tcp::SocketBuffer::new(vec![0; 32 * 1024]));
                            socket.set_timeout(Some(smoltcp::time::Duration::from_secs(90)));
                            socket.set_keep_alive(Some(smoltcp::time::Duration::from_secs(30)));
                            let here = IpListenEndpoint { addr: Some(IpAddress::v4(RELAY[0], RELAY[1], RELAY[2], RELAY[3])), port: 443 };
                            if socket.listen(here).is_ok() {
                                next_id += 1;
                                let now = std::time::Instant::now();
                                let handle = sockets.add(socket);
                                active_listen = Some(next_id);
                                connections.insert(next_id, Connection {
                                    id: next_id,
                                    handle,
                                    to_app: None,
                                    waiting: BytesMut::new(),
                                    gate: Arc::new(OutgoingGate::default()),
                                    started: false,
                                    app_done: false,
                                    opened: now,
                                    last_activity: now,
                                });
                            }
                        }
                        device.rx.push_back(packet);
                    }
                    None => {}
                }
            }
            Some(event) = from_app.recv() => {
                let (id, data) = match event {
                    FromApp::Data(id, bytes) => (id, Some(bytes)),
                    FromApp::Done(id) => (id, None),
                };
                if let Some(connection) = connections.get_mut(&id) {
                    match data {
                        Some(bytes) => {
                            connection.waiting.extend_from_slice(&bytes);
                            connection.last_activity = std::time::Instant::now();
                        }
                        None => connection.app_done = true,
                    }
                }
            }
            _ = tokio::time::sleep(wait) => {}
        }
        if connections.is_empty() && last_packet.elapsed() > IDLE {
            break;
        }
    }
    for connection in connections.values() {
        connection.gate.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ipv4(protocol: u8, to: [u8; 4], payload: &[u8]) -> Vec<u8> {
        let mut packet = vec![0u8; 20];
        packet[0] = 0x45;
        packet[2..4].copy_from_slice(&((20 + payload.len()) as u16).to_be_bytes());
        packet[9] = protocol;
        packet[12..16].copy_from_slice(&[10, 0, 0, 1]);
        packet[16..20].copy_from_slice(&to);
        packet.extend_from_slice(payload);
        packet
    }

    fn tcp(to_port: u16, flags: u8) -> Vec<u8> {
        let mut segment = vec![0u8; 20];
        segment[..2].copy_from_slice(&40000u16.to_be_bytes());
        segment[2..4].copy_from_slice(&to_port.to_be_bytes());
        segment[12] = 0x50;
        segment[13] = flags;
        segment
    }

    #[test]
    fn only_the_resolver_and_the_relays_tls_port_are_answered() {
        assert!(matches!(
            classify(&ipv4(6, RELAY, &tcp(443, 0x02))),
            Some(Inbound::Tcp { opening: true, .. })
        ));
        assert!(matches!(
            classify(&ipv4(6, RELAY, &tcp(443, 0x10))),
            Some(Inbound::Tcp { opening: false, .. })
        ));
        assert!(classify(&ipv4(6, RELAY, &tcp(80, 0x02))).is_none());
        assert!(classify(&ipv4(6, [1, 1, 1, 1], &tcp(443, 0x02))).is_none());
        let mut query = vec![0u8; 8];
        query[..2].copy_from_slice(&5000u16.to_be_bytes());
        query[2..4].copy_from_slice(&53u16.to_be_bytes());
        query.extend_from_slice(b"question");
        assert!(matches!(
            classify(&ipv4(17, RESOLVER, &query)),
            Some(Inbound::Dns { port: 5000, .. })
        ));
        assert!(classify(&ipv4(17, [8, 8, 8, 8], &query)).is_none());
        assert!(classify(&ipv4(1, RELAY, &[8, 0, 0, 0, 0, 0, 0, 0])).is_none());
    }

    #[test]
    fn a_resolver_reply_carries_valid_checksums() {
        let packet = udp_packet([10, 0, 0, 1], 5000, b"answer");
        assert_eq!(checksum(&[&packet[..20]]), 0);
        let pseudo = [10, 0, 0, 53, 10, 0, 0, 1, 0, 17, 0, 14];
        assert_eq!(checksum(&[&pseudo, &packet[20..]]), 0);
        assert_eq!(&packet[28..], b"answer");
    }
}
