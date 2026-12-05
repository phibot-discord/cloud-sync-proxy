//! The resolver a tunnel is told to use. The game's four hosts resolve to the relay itself, so that
//! only requests to them ever enter the tunnel; every other name is passed to this server's own
//! resolver and answered as usual.

use std::net::SocketAddr;
use std::time::Duration;

use tokio::net::UdpSocket;

use crate::{HOSTS, RELAY};

/// Fits inside the tunnel's 1280-byte IPv4 MTU (1280 - 20 IP - 8 UDP = 1252).
const MAX_DNS_PACKET: usize = 1232;

const BLOCKED_SUFFIXES: [&str; 6] = ["local", "internal", "localhost", "home.arpa", "lan", "arpa"];

fn is_blocked_name(name: &str) -> bool {
    let trimmed = name.trim_end_matches('.');
    BLOCKED_SUFFIXES
        .iter()
        .any(|s| trimmed == *s || trimmed.ends_with(&format!(".{s}")))
}

/// The first question of a query: its name in lower case, its type, and where it ends.
fn question(query: &[u8]) -> Option<(String, u16, usize)> {
    if query.len() < 12 || query.len() > MAX_DNS_PACKET {
        return None;
    }
    // Must be a standard query (QR = 0) with at least one question.
    if query[2] & 0x80 != 0 || u16::from_be_bytes([query[4], query[5]]) == 0 {
        return None;
    }
    let mut at = 12;
    let mut name = String::new();
    loop {
        let len = *query.get(at)? as usize;
        at += 1;
        if len == 0 {
            break;
        }
        if len > 63 {
            return None; // a pointer or an extended label: not something a question starts with
        }
        if !name.is_empty() {
            name.push('.');
        }
        if name.len() + len > 253 {
            return None;
        }
        name.push_str(&String::from_utf8_lossy(query.get(at..at + len)?).to_ascii_lowercase());
        at += len;
    }
    let qtype = u16::from_be_bytes([*query.get(at)?, *query.get(at + 1)?]);
    let _qclass = u16::from_be_bytes([*query.get(at + 2)?, *query.get(at + 3)?]);
    Some((name, qtype, at + 4))
}

/// The answer for one of the game's hosts: the relay's address and nothing else, so that there is
/// no other route for the game to try. None when the name is not one of them.
pub fn local_answer(query: &[u8]) -> Option<Vec<u8>> {
    let (name, qtype, end) = question(query)?;
    if query.len() < end || !HOSTS.contains(&name.as_str()) {
        return None;
    }
    let a = qtype == 1;
    let mut out = Vec::with_capacity(end + 16);
    out.extend_from_slice(&query[..2]);
    out.extend_from_slice(&[0x81, 0x80]); // a response, recursion available, no error
    out.extend_from_slice(&[0, 1, 0, a as u8, 0, 0, 0, 0]);
    out.extend_from_slice(&query[12..end]);
    if a {
        out.extend_from_slice(&[0xc0, 0x0c, 0, 1, 0, 1, 0, 0, 0, 60, 0, 4]);
        out.extend_from_slice(&RELAY);
    }
    Some(out)
}

fn error_reply(query: &[u8], rcode: u8) -> Vec<u8> {
    let mut out = query[..query.len().min(12)].to_vec();
    out.resize(12, 0);
    out[2] = 0x81;
    out[3] = 0x80 | (rcode & 0x0f);
    out[4..12].fill(0);
    out
}

/// Answers a DNS query that came through a tunnel.
pub async fn answer(query: Vec<u8>, upstream: SocketAddr) -> Vec<u8> {
    let Some((name, _, _)) = question(&query) else {
        return error_reply(&query, 1); // FORMERR
    };
    if let Some(local) = local_answer(&query) {
        return local;
    }
    if is_blocked_name(&name) {
        return error_reply(&query, 5); // REFUSED
    }
    let asked = async {
        let socket = UdpSocket::bind(if upstream.is_ipv4() {
            "0.0.0.0:0"
        } else {
            "[::]:0"
        })
        .await
        .ok()?;
        socket.connect(upstream).await.ok()?;
        socket.send(&query).await.ok()?;
        let mut reply = vec![0u8; MAX_DNS_PACKET + 1];
        let n = socket.recv(&mut reply).await.ok()?;
        if !(12..=MAX_DNS_PACKET).contains(&n) {
            return None;
        }
        reply.truncate(n);
        Some(reply)
    };
    match tokio::time::timeout(Duration::from_secs(4), asked).await {
        Ok(Some(reply)) => reply,
        _ => error_reply(&query, 2), // SERVFAIL
    }
}

/// This server's own resolver, from /etc/resolv.conf.
pub fn system_resolver() -> SocketAddr {
    std::fs::read_to_string("/etc/resolv.conf")
        .ok()
        .and_then(|text| {
            text.lines()
                .filter_map(|line| line.trim().strip_prefix("nameserver"))
                .find_map(|rest| rest.trim().parse::<std::net::IpAddr>().ok())
        })
        .map(|ip| SocketAddr::new(ip, 53))
        .unwrap_or_else(|| "1.1.1.1:53".parse().unwrap())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn query(name: &str, qtype: u16) -> Vec<u8> {
        let mut q = vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
        for label in name.split('.') {
            q.push(label.len() as u8);
            q.extend_from_slice(label.as_bytes());
        }
        q.extend_from_slice(&[0, (qtype >> 8) as u8, qtype as u8, 0, 1]);
        q
    }

    #[test]
    fn the_games_hosts_resolve_to_the_relay_and_only_over_ipv4() {
        let a = local_answer(&query("Open.TapApis.cn", 1)).unwrap();
        assert_eq!(&a[..2], &[0x12, 0x34]);
        assert_eq!(a[3] & 15, 0);
        assert_eq!(u16::from_be_bytes([a[6], a[7]]), 1);
        assert_eq!(&a[a.len() - 4..], &RELAY);
        let aaaa = local_answer(&query("rak3ffdi.cloud.tds1.tapapis.cn", 28)).unwrap();
        assert_eq!(u16::from_be_bytes([aaaa[6], aaaa[7]]), 0);
    }

    #[test]
    fn other_names_are_left_to_the_real_resolver() {
        assert!(local_answer(&query("example.com", 1)).is_none());
        assert!(local_answer(&query("evil.open.tapapis.cn.example.com", 1)).is_none());
        assert!(local_answer(&[0; 5]).is_none());
    }
}
