//! The WireGuard endpoint: one UDP port and any number of tunnels, each device with keys of its
//! own. A tunnel can be added or dropped while the others carry on.

use std::collections::{HashMap, HashSet};
use std::net::SocketAddr;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use anyhow::{anyhow, Context, Result};
use boringtun::noise::handshake::parse_handshake_anon;
use boringtun::noise::rate_limiter::RateLimiter;
use boringtun::noise::{Packet, Tunn, TunnResult};
use boringtun::x25519::{PublicKey, StaticSecret};
use tokio::net::UdpSocket;
use tokio::sync::mpsc;

use crate::stack;

pub type Key = [u8; 32];

/// A device that may connect: its public key, and for how much longer.
pub struct Lease {
    pub key: Key,
    pub left: Duration,
    pub port: u16,
}

pub const MAX_PORTS: u16 = 100;

pub type Seen = Arc<Mutex<HashMap<Key, Instant>>>;

const NOTE_EVERY: Duration = Duration::from_secs(60);

/// A key that is not on the list is asked about once, then left alone for this long: a phone
/// whose tunnel has ended keeps knocking, and must not cost a question each time.
const ASK_AGAIN_AFTER: Duration = Duration::from_secs(600);
/// A first handshake is kept this long for the list to arrive, then answered.
const HOLD_HANDSHAKE: Duration = Duration::from_secs(8);

const STACK_RX_QUEUE: usize = 256;
const STACK_TX_QUEUE: usize = 2048;

struct Peer {
    tunnel: Tunn,
    index: u32,
    /// Where its last authenticated packet came from.
    endpoint: Option<SocketAddr>,
    /// None for a peer of this proxy's own (see `peer` in main.rs), which does not end.
    until: Option<Instant>,
    /// Its end of the network, made when its first packet arrives.
    stack: Option<mpsc::Sender<Vec<u8>>>,
    noted: Option<Instant>,
}

struct Endpoint {
    socket: UdpSocket,
    secret: StaticSecret,
    public: PublicKey,
    /// Checks a packet's first MAC before anything costly is done with it, and answers a flood
    /// of handshakes with cookies.
    limiter: RateLimiter,
    by_key: HashMap<Key, Peer>,
    by_index: HashMap<u32, Key>,
    last_index: u32,
    to_tunnels: mpsc::Sender<(Key, Vec<u8>)>,
    shared: Arc<stack::Shared>,
    out: Vec<u8>,
    /// Tells whoever follows the Worker's list that a device not on it has knocked.
    knock: mpsc::Sender<()>,
    asked: HashMap<Key, Instant>,
    /// Keys whose tunnel ended here. Keys are never reused, so these are never asked about again.
    ended: HashSet<Key>,
    /// The first handshake of a device that was not on the list, kept until the list has been read again.
    held: HashMap<Key, (Vec<u8>, SocketAddr, Instant)>,
    seen: Seen,
}

impl Endpoint {
    fn add(&mut self, key: Key, until: Option<Instant>) -> Result<()> {
        // WireGuard's session ids carry the tunnel's index in their upper 24 bits.
        let index = (1..=0x00ff_ffffu32)
            .map(|step| (self.last_index + step) & 0x00ff_ffff)
            .find(|candidate| !self.by_index.contains_key(candidate))
            .context("no tunnel index left")?;
        let tunnel = Tunn::new(
            self.secret.clone(),
            PublicKey::from(key),
            None,
            None,
            index,
            None,
        )
        .map_err(|e| anyhow!("tunnel: {e}"))?;
        self.last_index = index;
        self.by_index.insert(index, key);
        self.by_key.insert(
            key,
            Peer {
                tunnel,
                index,
                endpoint: None,
                until,
                stack: None,
                noted: None,
            },
        );
        Ok(())
    }

    fn remove(&mut self, key: &Key) {
        // Dropping the peer closes its stack, and with it the connections it had open.
        if let Some(peer) = self.by_key.remove(key) {
            self.by_index.remove(&peer.index);
            if self.ended.len() > 50_000 {
                self.ended.clear();
            }
            self.ended.insert(*key);
        }
    }

    /// A datagram from the network.
    async fn datagram(&mut self, data: &[u8], from: SocketAddr) {
        let packet = match self
            .limiter
            .verify_packet(Some(from.ip()), data, &mut self.out)
        {
            Ok(packet) => packet,
            Err(TunnResult::WriteToNetwork(cookie)) => {
                let _ = self.socket.send_to(cookie, from).await;
                return;
            }
            Err(_) => return,
        };
        let key = match &packet {
            // The only packet that names its sender: by the public key sealed inside it.
            Packet::HandshakeInit(first) => {
                match parse_handshake_anon(&self.secret, &self.public, first) {
                    Ok(half) => half.peer_static_public,
                    Err(_) => return,
                }
            }
            Packet::HandshakeResponse(p) => match self.by_index.get(&(p.receiver_idx >> 8)) {
                Some(key) => *key,
                None => return,
            },
            Packet::PacketCookieReply(p) => match self.by_index.get(&(p.receiver_idx >> 8)) {
                Some(key) => *key,
                None => return,
            },
            Packet::PacketData(p) => match self.by_index.get(&(p.receiver_idx >> 8)) {
                Some(key) => *key,
                None => return,
            },
        };
        let Some(peer) = self.by_key.get_mut(&key) else {
            // Not on the list. A tunnel made a moment ago is not on it yet, so ask for the
            // list now and keep this handshake to answer when it comes. A key whose tunnel ended
            // here, or that was asked about lately, is a phone whose time is up still knocking.
            let worth_asking = !self.ended.contains(&key)
                && self
                    .asked
                    .get(&key)
                    .is_none_or(|at| at.elapsed() > ASK_AGAIN_AFTER);
            if matches!(packet, Packet::HandshakeInit(_)) && worth_asking {
                if self.asked.len() > 10_000 {
                    self.asked.clear();
                }
                self.asked.insert(key, Instant::now());
                if self.held.len() < 256 {
                    self.held.insert(key, (data.to_vec(), from, Instant::now()));
                }
                let _ = self.knock.try_send(());
            }
            return;
        };
        let result = peer
            .tunnel
            .decapsulate(Some(from.ip()), data, &mut self.out);
        if matches!(
            result,
            TunnResult::WriteToNetwork(_) | TunnResult::WriteToTunnelV4(..)
        ) && peer.noted.is_none_or(|at| at.elapsed() >= NOTE_EVERY)
        {
            peer.noted = Some(Instant::now());
            if let Ok(mut seen) = self.seen.lock() {
                seen.insert(key, Instant::now());
            }
        }
        match result {
            TunnResult::WriteToNetwork(reply) => {
                let _ = self.socket.send_to(reply, from).await;
                peer.endpoint = Some(from);
                // What was waiting for the handshake to finish.
                while let TunnResult::WriteToNetwork(more) =
                    peer.tunnel.decapsulate(None, &[], &mut self.out)
                {
                    let _ = self.socket.send_to(more, from).await;
                }
            }
            TunnResult::WriteToTunnelV4(inner, _) => {
                peer.endpoint = Some(from);
                let mut packet = inner.to_vec();
                if let Some(stack) = &peer.stack {
                    match stack.try_send(packet) {
                        Ok(()) | Err(mpsc::error::TrySendError::Full(_)) => return,
                        Err(mpsc::error::TrySendError::Closed(put_away)) => packet = put_away,
                    }
                }
                // Its stack was never made, or was put away for having nothing to do.
                let (to_stack, packets) = mpsc::channel(STACK_RX_QUEUE);
                let back = self.to_tunnels.clone();
                tokio::spawn(stack::run(
                    key,
                    packets,
                    move |packet| {
                        let _ = back.try_send((key, packet));
                    },
                    self.shared.clone(),
                ));
                let _ = to_stack.try_send(packet);
                peer.stack = Some(to_stack);
            }
            _ => {}
        }
    }

    /// A packet from a tunnel's stack, to seal and send to its device.
    async fn outbound(&mut self, key: Key, packet: Vec<u8>) {
        let Some(peer) = self.by_key.get_mut(&key) else {
            return;
        };
        let Some(to) = peer.endpoint else { return };
        if let TunnResult::WriteToNetwork(sealed) = peer.tunnel.encapsulate(&packet, &mut self.out)
        {
            let _ = self.socket.send_to(sealed, to).await;
        }
    }

    /// The Worker's list of devices that have a tunnel right now, in full.
    async fn listed(&mut self, list: Vec<Lease>) {
        let now = Instant::now();
        let on_list: HashSet<Key> = list.iter().map(|lease| lease.key).collect();
        let mut new = Vec::new();
        for lease in list {
            match self.by_key.get_mut(&lease.key) {
                Some(peer) if peer.until.is_some() => peer.until = Some(now + lease.left),
                Some(_) => {}
                None => match self.add(lease.key, Some(now + lease.left)) {
                    Ok(()) => new.push(lease.key),
                    Err(e) => eprintln!("a tunnel could not be added: {e}"),
                },
            }
        }
        let gone: Vec<Key> = self
            .by_key
            .iter()
            .filter(|(key, peer)| peer.until.is_some() && !on_list.contains(*key))
            .map(|(key, _)| *key)
            .collect();
        for key in gone {
            self.remove(&key);
        }
        // A device that knocked before it was on the list gets its answer now, not on its next try.
        for key in new {
            self.asked.remove(&key);
            if let Some((handshake, from, at)) = self.held.remove(&key) {
                if at.elapsed() < HOLD_HANDSHAKE {
                    self.datagram(&handshake, from).await;
                }
            }
        }
    }

    /// Four times a second: WireGuard's own timers, and now and then the tunnels whose time is up.
    async fn tick(&mut self, count: u64) {
        for peer in self.by_key.values_mut() {
            if let TunnResult::WriteToNetwork(due) = peer.tunnel.update_timers(&mut self.out) {
                if let Some(to) = peer.endpoint {
                    let _ = self.socket.send_to(due, to).await;
                }
            }
        }
        if count % 4 == 0 {
            self.limiter.reset_count();
            // The list is read about once a minute; time runs out here in between, and when the Worker cannot be reached.
            let now = Instant::now();
            let over: Vec<Key> = self
                .by_key
                .iter()
                .filter(|(_, peer)| peer.until.is_some_and(|until| until <= now))
                .map(|(key, _)| *key)
                .collect();
            for key in over {
                self.remove(&key);
            }
            self.held
                .retain(|_, (_, _, at)| at.elapsed() < HOLD_HANDSHAKE);
        }
    }
}

async fn serve_port(
    port: u16,
    secret: Key,
    own: Vec<Key>,
    mut leases: mpsc::UnboundedReceiver<Vec<Lease>>,
    knock: mpsc::Sender<()>,
    seen: Seen,
    shared: Arc<stack::Shared>,
) -> Result<()> {
    let socket = UdpSocket::bind(("0.0.0.0", port))
        .await
        .with_context(|| format!("UDP port {port} could not be opened"))?;
    let secret = StaticSecret::from(secret);
    let public = PublicKey::from(&secret);
    let (to_tunnels, mut from_stacks) = mpsc::channel::<(Key, Vec<u8>)>(STACK_TX_QUEUE);
    let mut endpoint = Endpoint {
        socket,
        limiter: RateLimiter::new(&public, 200),
        secret,
        public,
        by_key: HashMap::new(),
        by_index: HashMap::new(),
        last_index: 0,
        to_tunnels,
        shared,
        out: vec![0u8; 65535],
        knock,
        asked: HashMap::new(),
        ended: HashSet::new(),
        held: HashMap::new(),
        seen,
    };
    for key in own {
        endpoint.add(key, None)?;
    }
    let mut datagram = vec![0u8; 65535];
    let mut tick = tokio::time::interval(Duration::from_millis(250));
    let mut ticks = 0u64;

    loop {
        tokio::select! {
            received = endpoint.socket.recv_from(&mut datagram) => {
                if let Ok((length, from)) = received {
                    endpoint.datagram(&datagram[..length], from).await;
                }
            }
            Some((key, packet)) = from_stacks.recv() => endpoint.outbound(key, packet).await,
            Some(list) = leases.recv() => endpoint.listed(list).await,
            _ = tick.tick() => {
                ticks += 1;
                endpoint.tick(ticks).await;
            }
        }
    }
}

pub struct Ports {
    pub base: u16,
    pub open: u16,
    pub per_port: u32,
}

impl Ports {
    fn limit(&self) -> u16 {
        let avail = 65536u32.saturating_sub(u32::from(self.base));
        avail.min(u32::from(MAX_PORTS)) as u16
    }

    fn wanted(&self, count: &HashMap<u16, usize>) -> u16 {
        let limit = self.limit();
        let used = count
            .keys()
            .filter(|port| **port >= self.base && **port - self.base < limit)
            .map(|port| port - self.base + 1)
            .max()
            .unwrap_or(0);
        let open = self.open.max(used).clamp(1, limit);
        let nearly_full = (0..open).all(|i| {
            count.get(&(self.base + i)).copied().unwrap_or(0) as u64 * 10
                >= u64::from(self.per_port) * 9
        });
        if nearly_full && open < limit {
            open + 1
        } else {
            open
        }
    }
}

/// Serves tunnels on `ports.open` UDP ports from `ports.base` up, one task each, opening more
/// as the Worker's list fills them, until the process ends. `own` are peers that never end, on the
/// first port; `leases` brings, each time, the full list of devices the Worker has lent a tunnel;
/// `knock` is told when a device that is not on that list tries to connect.
#[allow(clippy::too_many_arguments)]
pub async fn run(
    ports: Ports,
    secret: Key,
    own: Vec<Key>,
    mut leases: mpsc::Receiver<Vec<Lease>>,
    knock: mpsc::Sender<()>,
    seen: Seen,
    shared: Arc<stack::Shared>,
) -> Result<()> {
    let mut tasks: HashMap<u16, mpsc::UnboundedSender<Vec<Lease>>> = HashMap::new();
    let spawn = |port: u16, own: Vec<Key>| {
        let (tx, rx) = mpsc::unbounded_channel();
        let task = tokio::spawn(serve_port(
            port,
            secret,
            own,
            rx,
            knock.clone(),
            seen.clone(),
            shared.clone(),
        ));
        (tx, task)
    };
    let (first, mut first_task) = spawn(ports.base, own);
    tasks.insert(ports.base, first);
    for i in 1..ports.wanted(&HashMap::new()) {
        let port = ports.base + i;
        let (tx, task) = spawn(port, Vec::new());
        tokio::spawn(report_failure(port, task));
        tasks.insert(port, tx);
    }
    loop {
        tokio::select! {
            ended = &mut first_task => {
                return match ended {
                    Ok(result) => result,
                    Err(e) => Err(anyhow!("the first port stopped: {e}")),
                };
            }
            list = leases.recv() => {
                let Some(list) = list else {
                    let ended = (&mut first_task).await;
                    return ended.map_err(|e| anyhow!("the first port stopped: {e}"))?;
                };
                let limit = ports.limit();
                let mut by_port: HashMap<u16, Vec<Lease>> = HashMap::new();
                for lease in list {
                    if lease.port >= ports.base && lease.port - ports.base < limit {
                        by_port.entry(lease.port).or_default().push(lease);
                    }
                }
                let count = by_port.iter().map(|(port, list)| (*port, list.len())).collect();
                tasks.retain(|_, tx| !tx.is_closed());
                for i in 0..ports.wanted(&count) {
                    let port = ports.base + i;
                    if let std::collections::hash_map::Entry::Vacant(slot) = tasks.entry(port) {
                        let (tx, task) = spawn(port, Vec::new());
                        tokio::spawn(report_failure(port, task));
                        slot.insert(tx);
                        eprintln!("UDP {port} opened");
                    }
                }
                for (port, tx) in &tasks {
                    let _ = tx.send(by_port.remove(port).unwrap_or_default());
                }
            }
        }
    }
}

async fn report_failure(port: u16, task: tokio::task::JoinHandle<Result<()>>) {
    match task.await {
        Ok(Err(e)) => eprintln!("UDP {port} stopped: {e:#}"),
        Err(e) => eprintln!("UDP {port} stopped: {e}"),
        Ok(Ok(())) => {}
    }
}
