//! cloud-sync-proxy: lets an unmodified Phigros (TapTap CN build) sign in and sync against the
//! cloud-sync Worker. A phone joins a WireGuard tunnel that reaches two addresses only: a
//! resolver, which answers the game's four TapTap hosts with the second address, and that
//! address, where this proxy takes the game's TLS connections under a certificate authority the
//! phone trusts and passes each request to the Worker. Nothing else is carried.
//!
//!   cloud-sync-proxy init --host <address players reach> [--port 21000] [--ports 10] [--per-port 1000] [--upstream URL] [--ca FILE]
//!   PHI_SERVICE_KEY=... cloud-sync-proxy publish      tell the Worker where the proxy is
//!   cloud-sync-proxy run [--verbose]                    serve tunnels the Worker has lent
//!   cloud-sync-proxy peer                               a tunnel of your own, for testing
//!
//! Everything it keeps is in the data folder (--data, default ./data): its WireGuard key, the
//! certificate authority and its key, and the key it shows the Worker.

mod dns;
mod mitm;
mod stack;
mod wg;

use std::collections::HashMap;
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use anyhow::{bail, Context, Result};
use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use boringtun::x25519::{PublicKey, StaticSecret};
use ring::rand::{SecureRandom, SystemRandom};
use serde::{Deserialize, Serialize};
use tokio::sync::{mpsc, Semaphore};

/// The hosts the game signs in and saves through. Routing at the Worker is by path, so all four
/// can be sent to the one place.
pub const HOSTS: [&str; 4] = [
    "rak3ffdi.cloud.tds1.tapapis.cn",
    "accounts.taptap.cn",
    "accounts.tapapis.cn",
    "open.tapapis.cn",
];
/// Inside a tunnel: the resolver, and where the game's hosts are said to be.
pub const RESOLVER: [u8; 4] = [10, 0, 0, 53];
pub const RELAY: [u8; 4] = [10, 0, 0, 80];

#[derive(Serialize, Deserialize)]
struct Settings {
    host: String,
    port: u16,
    #[serde(default = "default_ports")]
    ports: u16,
    #[serde(default = "default_per_port")]
    per_port: u32,
    upstream: String,
}

fn default_ports() -> u16 {
    10
}

fn default_per_port() -> u32 {
    1000
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct OwnPeer {
    public_key: String,
}

fn random<const N: usize>() -> Result<[u8; N]> {
    let mut bytes = [0u8; N];
    SystemRandom::new()
        .fill(&mut bytes)
        .map_err(|_| anyhow::anyhow!("no randomness available"))?;
    Ok(bytes)
}

fn write_private(path: &Path, contents: &str) -> Result<()> {
    let mut file = std::fs::OpenOptions::new()
        .write(true)
        .create(true)
        .truncate(true)
        .mode(0o600)
        .open(path)?;
    file.write_all(contents.as_bytes())?;
    Ok(())
}

fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).with_context(|| {
        format!(
            "{} is missing; run `cloud-sync-proxy init` first",
            path.display()
        )
    })
}

fn key_from(text: &str) -> Result<wg::Key> {
    STANDARD
        .decode(text.trim())?
        .try_into()
        .map_err(|_| anyhow::anyhow!("a WireGuard key is 32 bytes"))
}

fn public_of(secret: wg::Key) -> String {
    STANDARD.encode(PublicKey::from(&StaticSecret::from(secret)).as_bytes())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

struct Data(PathBuf);

impl Data {
    fn at(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }

    fn settings(&self) -> Result<Settings> {
        Ok(serde_json::from_str(&read(&self.at("settings.json"))?)?)
    }

    fn secret(&self) -> Result<wg::Key> {
        key_from(&read(&self.at("server.key"))?)
    }

    fn own_peers(&self) -> Result<Vec<OwnPeer>> {
        match std::fs::read_to_string(self.at("peers.json")) {
            Ok(text) => Ok(serde_json::from_str(&text)?),
            Err(_) => Ok(Vec::new()),
        }
    }
}

fn valid_host(host: &str) -> bool {
    !host.is_empty()
        && host.len() <= 253
        && host
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'-')
}

fn max_ports_from(port: u16) -> u16 {
    65536u32
        .saturating_sub(u32::from(port))
        .min(u32::from(wg::MAX_PORTS)) as u16
}

fn init(data: &Data, flags: &HashMap<String, String>) -> Result<()> {
    std::fs::create_dir_all(&data.0)?;
    std::fs::set_permissions(&data.0, std::os::unix::fs::PermissionsExt::from_mode(0o700))?;
    let known = data.settings().ok();
    let host = flags
        .get("host")
        .cloned()
        .or(known.as_ref().map(|s| s.host.clone()))
        .context("--host is needed: the name or address players' phones reach this server at")?
        .trim()
        .to_string();
    if !valid_host(&host) {
        bail!("--host must be 1..=253 characters of [A-Za-z0-9.-]");
    }
    let port: u16 = match flags.get("port") {
        Some(port) => port.parse().context("--port takes a number")?,
        None => known.as_ref().map_or(21000, |s| s.port),
    };
    if port == 0 {
        bail!("--port must be between 1 and 65535");
    }
    let ports: u16 = match flags.get("ports") {
        Some(n) => n.parse().context("--ports takes a number")?,
        None => known.as_ref().map_or(default_ports(), |s| s.ports),
    };
    if ports == 0 || ports > wg::MAX_PORTS || u32::from(port) + u32::from(ports) > 65536 {
        bail!("--ports takes 1 to {} ports that fit after --port", wg::MAX_PORTS);
    }
    let per_port: u32 = match flags.get("per-port") {
        Some(n) => n.parse().context("--per-port takes a number")?,
        None => known.as_ref().map_or(default_per_port(), |s| s.per_port),
    };
    if per_port == 0 || per_port > 100_000 {
        bail!("--per-port takes 1 to 100000");
    }
    let upstream = flags
        .get("upstream")
        .cloned()
        .or(known.map(|s| s.upstream))
        .unwrap_or_else(|| "https://save.phibot.dev".into());
    std::fs::write(
        data.at("settings.json"),
        serde_json::to_string_pretty(&Settings {
            host: host.clone(),
            port,
            ports,
            per_port,
            upstream: upstream.trim_end_matches('/').into(),
        })?,
    )?;

    if !data.at("server.key").exists() {
        write_private(&data.at("server.key"), &STANDARD.encode(random::<32>()?))?;
    }
    if !data.at("relay.key").exists() {
        write_private(&data.at("relay.key"), &hex(&random::<32>()?))?;
    }
    if let Some(file) = flags.get("ca") {
        // An authority players already trust: its private key and certificate, in one PEM file.
        let pem =
            std::fs::read_to_string(file).with_context(|| format!("{file} could not be read"))?;
        mitm::Authority::from_pem(&pem)?;
        write_private(&data.at("ca.pem"), &pem)?;
    } else if !data.at("ca.pem").exists() {
        write_private(&data.at("ca.pem"), &mitm::Authority::generate()?)?;
    }
    let authority = mitm::Authority::from_pem(&read(&data.at("ca.pem"))?)?;
    std::fs::write(data.at("ca.crt"), &authority.cert_pem)?;

    println!("Proxy for {host}, forwarding to {upstream}");
    println!(
        "  data folder   {}  (private keys: keep it off shared storage)",
        data.0.display()
    );
    println!(
        "  open          UDP {port}-{} to this server ({ports} at first, more as they fill)",
        u32::from(port) + u32::from(max_ports_from(port)) - 1
    );
    println!("  then          PHI_SERVICE_KEY=... cloud-sync-proxy publish   (once, and after changing host or port)");
    println!("                cloud-sync-proxy run");
    Ok(())
}

async fn publish(data: &Data) -> Result<()> {
    let service_key = std::env::var("PHI_SERVICE_KEY")
        .context("PHI_SERVICE_KEY is not set: the key the Worker shares with the web UI")?;
    let settings = data.settings()?;
    let authority = mitm::Authority::from_pem(&read(&data.at("ca.pem"))?)?;
    let relay_key = read(&data.at("relay.key"))?;
    let body = serde_json::json!({
        "host": settings.host,
        "port": settings.port,
        "ports": settings.ports,
        "perPort": settings.per_port,
        "serverPublicKey": public_of(data.secret()?),
        "caCert": authority.cert_pem.trim(),
        // The Worker is given only the hash of the key this proxy asks it for tunnels with.
        "relayKeyHash": hex(ring::digest::digest(&ring::digest::SHA256, relay_key.trim().as_bytes()).as_ref()),
    });
    let upstream = mitm::Upstream::new(&settings.upstream, false, None)?;
    let answer = upstream
        .client
        .put(format!("{}/relay", upstream.base))
        .bearer_auth(service_key)
        .header("content-type", "application/json")
        .body(body.to_string())
        .send()
        .await?;
    let status = answer.status();
    println!(
        "{} {}",
        status.as_u16(),
        answer.text().await.unwrap_or_default()
    );
    if !status.is_success() {
        bail!("the Worker did not take it");
    }
    Ok(())
}

/// A tunnel that does not end, for the operator's own device.
fn peer(data: &Data) -> Result<()> {
    let settings = data.settings()?;
    let secret = random::<32>()?;
    let mut own = data.own_peers()?;
    own.push(OwnPeer {
        public_key: public_of(secret),
    });
    write_private(&data.at("peers.json"), &serde_json::to_string_pretty(&own)?)?;
    println!(
        "[Interface]\nPrivateKey = {}\nAddress = 10.0.0.1/32\nDNS = 10.0.0.53\n\n[Peer]\nPublicKey = {}\nAllowedIPs = 10.0.0.53/32, 10.0.0.80/32\nEndpoint = {}:{}\nPersistentKeepalive = 25",
        STANDARD.encode(secret),
        public_of(data.secret()?),
        settings.host,
        settings.port,
    );
    eprintln!(
        "\nAdded to {}. Restart the proxy for it to take effect.",
        data.at("peers.json").display()
    );
    Ok(())
}

#[derive(Deserialize)]
struct Listed {
    #[serde(default)]
    version: Option<i64>,
    #[serde(default)]
    unchanged: bool,
    #[serde(default)]
    peers: Vec<ListedPeer>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ListedPeer {
    public_key: String,
    seconds_left: f64,
    #[serde(default)]
    port: Option<u16>,
}

const REPORT_EVERY: Duration = Duration::from_secs(3600);

/// Outside the regular reading of the list, a knock may bring one forward this often at most,
/// and this many times in ten minutes: what a stranger can make this proxy ask the Worker.
const KNOCK_GAP: Duration = Duration::from_secs(3);
const KNOCKS_PER_TEN_MINUTES: u32 = 30;

/// Reads the Worker's list of devices that have a tunnel right now: every `every`, and at
/// once when a device that is not on it knocks, which is how a tunnel made a moment ago works
/// straight away without the list being read every few seconds.
#[allow(clippy::too_many_arguments)]
async fn follow_leases(
    upstream: Arc<mitm::Upstream>,
    relay_key: String,
    every: Duration,
    base: u16,
    seen: wg::Seen,
    mut knock: mpsc::Receiver<()>,
    leases: mpsc::Sender<Vec<wg::Lease>>,
) {
    let mut failing = false;
    let mut window = Instant::now();
    let mut knocks = 0u32;
    let mut since: i64 = -1;
    let mut waiting: HashMap<wg::Key, Instant> = HashMap::new();
    let mut reported: HashMap<wg::Key, Instant> = HashMap::new();
    loop {
        if let Ok(mut fresh) = seen.lock() {
            for (key, at) in fresh.drain() {
                waiting.insert(key, at);
            }
        }
        let due: Vec<(wg::Key, Instant)> = waiting
            .iter()
            .filter(|(key, _)| {
                reported
                    .get(*key)
                    .is_none_or(|at| at.elapsed() >= REPORT_EVERY)
            })
            .map(|(key, at)| (*key, *at))
            .take(5000)
            .collect();
        let used: Vec<serde_json::Value> = due
            .iter()
            .map(|(key, at)| {
                serde_json::json!({
                    "publicKey": STANDARD.encode(key),
                    "secondsAgo": at.elapsed().as_secs_f64().floor(),
                })
            })
            .collect();
        let asked = async {
            let answer = upstream
                .client
                .post(format!("{}/relay/peers", upstream.base))
                .bearer_auth(&relay_key)
                .header("content-type", "application/json")
                .body(serde_json::json!({ "since": since, "used": used }).to_string())
                .send()
                .await?
                .error_for_status()?;
            let listed: Listed = serde_json::from_slice(&answer.bytes().await?)?;
            anyhow::Ok(listed)
        };
        match asked.await {
            Ok(listed) => {
                if failing {
                    eprintln!("the Worker answers again");
                }
                failing = false;
                let now = Instant::now();
                for (key, _) in &due {
                    waiting.remove(key);
                    reported.insert(*key, now);
                }
                if reported.len() > 200_000 {
                    reported.retain(|_, at| at.elapsed() < REPORT_EVERY);
                }
                if !listed.unchanged {
                    let list: Vec<wg::Lease> = listed
                        .peers
                        .iter()
                        .filter_map(|p| {
                            Some(wg::Lease {
                                key: key_from(&p.public_key).ok()?,
                                left: Duration::try_from_secs_f64(p.seconds_left).ok()?,
                                port: p.port.unwrap_or(base),
                            })
                        })
                        .collect();
                    if upstream.verbose {
                        eprintln!("list read: {} tunnel(s) running", list.len());
                    }
                    if leases.send(list).await.is_err() {
                        return;
                    }
                }
                since = listed.version.unwrap_or(-1);
            }
            Err(e) => {
                if !failing {
                    // Once per outage. Tunnels already known carry on until their time is up.
                    eprintln!("the Worker's list of tunnels could not be read, so new ones will not work: {e:#}");
                }
                failing = true;
            }
        }
        let read = Instant::now();
        let regular = tokio::time::sleep(every);
        tokio::pin!(regular);
        loop {
            tokio::select! {
                _ = &mut regular => break,
                knocked = knock.recv() => {
                    if knocked.is_none() {
                        regular.as_mut().await;
                        break;
                    }
                    if window.elapsed() > Duration::from_secs(600) {
                        window = Instant::now();
                        knocks = 0;
                    }
                    if knocks < KNOCKS_PER_TEN_MINUTES {
                        knocks += 1;
                        tokio::time::sleep(KNOCK_GAP.saturating_sub(read.elapsed())).await;
                        break;
                    }
                }
            }
        }
        while knock.try_recv().is_ok() {}
    }
}

async fn run(data: &Data, flags: &HashMap<String, String>) -> Result<()> {
    let settings = data.settings()?;
    if settings.port == 0 {
        bail!("settings.json has invalid port 0");
    }
    let tls = mitm::acceptor(mitm::Authority::from_pem(&read(&data.at("ca.pem"))?)?)?;
    let relay_key_raw = std::fs::read_to_string(data.at("relay.key")).ok();
    let relay_key_hash = relay_key_raw.as_deref().map(|k| {
        hex(ring::digest::digest(&ring::digest::SHA256, k.trim().as_bytes()).as_ref())
    });
    let upstream = Arc::new(mitm::Upstream::new(
        &settings.upstream,
        flags.contains_key("verbose"),
        relay_key_hash,
    )?);
    let resolver = match flags.get("dns") {
        Some(address) => address
            .parse()
            .context("--dns takes an address and port, like 1.1.1.1:53")?,
        None => dns::system_resolver(),
    };
    let shared = Arc::new(stack::Shared {
        tls,
        upstream: upstream.clone(),
        resolver,
        dns_slots: Arc::new(Semaphore::new(256)),
    });
    let own = data
        .own_peers()?
        .iter()
        .map(|p| key_from(&p.public_key))
        .collect::<Result<Vec<_>>>()?;
    let every = Duration::from_secs(
        flags
            .get("poll")
            .and_then(|s| s.parse().ok())
            .unwrap_or(60)
            .max(1),
    );
    let (lease_tx, leases) = mpsc::channel(4);
    let (knock_tx, knock) = mpsc::channel(1);
    let seen: wg::Seen = Default::default();
    match relay_key_raw {
        Some(key) if !flags.contains_key("offline") => {
            tokio::spawn(follow_leases(
                upstream.clone(),
                key.trim().to_string(),
                every,
                settings.port,
                seen.clone(),
                knock,
                lease_tx,
            ));
        }
        _ => std::mem::forget(lease_tx), // only this proxy's own peers
    }
    let ports = settings.ports.clamp(1, max_ports_from(settings.port));
    eprintln!(
        "cloud-sync-proxy: UDP {}-{} -> {} ({} peer(s) of its own, names resolved by {})",
        settings.port,
        u32::from(settings.port) + u32::from(ports) - 1,
        settings.upstream,
        own.len(),
        resolver
    );
    let mut stop = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate())?;
    let open = wg::Ports {
        base: settings.port,
        open: ports,
        per_port: settings.per_port,
    };
    tokio::select! {
        ended = wg::run(open, data.secret()?, own, leases, knock_tx, seen, shared) => ended,
        _ = tokio::signal::ctrl_c() => Ok(()),
        _ = stop.recv() => Ok(()),
    }
}

#[tokio::main]
async fn main() -> Result<()> {
    let mut command = String::from("run");
    let mut flags = HashMap::new();
    let mut args = std::env::args().skip(1).peekable();
    let mut first = true;
    while let Some(arg) = args.next() {
        match arg.strip_prefix("--") {
            Some(name) => {
                let value = match args.peek() {
                    Some(next) if !next.starts_with("--") => args.next().unwrap_or_default(),
                    _ => String::from("true"),
                };
                flags.insert(name.to_string(), value);
            }
            None if first => command = arg,
            None => bail!("unexpected argument: {arg}"),
        }
        first = false;
    }
    let data = Data(PathBuf::from(
        flags
            .get("data")
            .cloned()
            .or(std::env::var("CLOUD_SYNC_PROXY_DATA").ok())
            .unwrap_or_else(|| "data".into()),
    ));
    match command.as_str() {
        "init" => init(&data, &flags),
        "publish" => publish(&data).await,
        "peer" => peer(&data),
        "run" => run(&data, &flags).await,
        _ => {
            eprintln!("usage: cloud-sync-proxy [init --host H [--port N] [--ports N] [--per-port N] [--upstream URL] [--ca FILE] | publish | run [--verbose] | peer] [--data DIR]");
            std::process::exit(2);
        }
    }
}
