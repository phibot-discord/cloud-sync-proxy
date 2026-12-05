//! What a tunnel's connections meet: TLS under one of TapTap's names, and behind it the Worker.

use std::collections::HashMap;
use std::convert::Infallible;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use anyhow::{Context, Result};
use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use bytes::{Bytes, BytesMut};
use http_body_util::{BodyExt, Full, Limited};
use hyper::body::Incoming;
use hyper::service::service_fn;
use hyper::{Method, Request, Response, StatusCode};
use hyper_util::rt::{TokioIo, TokioTimer};
use rcgen::{
    BasicConstraints, Certificate, CertificateParams, CustomExtension, DistinguishedName, DnType,
    ExtendedKeyUsagePurpose, IsCa, KeyPair, KeyUsagePurpose,
};
use ring::hmac;
use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};
use rustls::server::{ClientHello, ResolvesServerCert};
use rustls::sign::CertifiedKey;
use time::OffsetDateTime;
use tokio::io::{AsyncRead, AsyncWrite};
use tokio_rustls::TlsAcceptor;

use crate::HOSTS;

/// The names the certificate authority may vouch for: a device that trusts it has handed over
/// nothing else.
const PERMITTED: [&str; 2] = ["taptap.cn", "tapapis.cn"];

/// The certificate authority players install, and its key.
pub struct Authority {
    issuer: Certificate,
    key: KeyPair,
    /// The certificate exactly as players have it.
    pub cert_pem: String,
}

fn block(pem: &str, label: &str) -> Option<String> {
    let begin = format!("-----BEGIN {label}-----");
    let end = format!("-----END {label}-----");
    let from = pem.find(&begin)?;
    let to = pem[from..].find(&end)? + from + end.len();
    Some(format!("{}\n", &pem[from..to]))
}

fn der(tag: u8, content: &[u8]) -> Vec<u8> {
    assert!(content.len() < 128, "short form lengths only");
    [&[tag, content.len() as u8][..], content].concat()
}

/// The nameConstraints extension: permitted subtrees, one DNS name each.
fn name_constraints(domains: &[&str]) -> Vec<u8> {
    let subtrees: Vec<u8> = domains
        .iter()
        .flat_map(|d| der(0x30, &der(0x82, d.as_bytes())))
        .collect();
    der(0x30, &der(0xa0, &subtrees))
}

impl Authority {
    /// From PEM text holding the authority's private key and its certificate.
    pub fn from_pem(pem: &str) -> Result<Self> {
        let cert_pem = block(pem, "CERTIFICATE").context("the CA file has no certificate")?;
        let key_pem =
            block(pem, "PRIVATE KEY").context("the CA file has no private key (PKCS#8)")?;
        let key = KeyPair::from_pem(&key_pem).context("the CA's private key could not be read")?;
        // Signing only needs the authority's name and key, which this copy has; what players
        // installed is cert_pem as it stands.
        let issuer = CertificateParams::from_ca_cert_pem(&cert_pem)
            .context("the CA certificate could not be read")?
            .self_signed(&key)?;
        Ok(Self {
            issuer,
            key,
            cert_pem,
        })
    }

    /// A new authority, as PEM: private key, then certificate.
    pub fn generate() -> Result<String> {
        let key = KeyPair::generate()?;
        let mut params = CertificateParams::default();
        let mut name = DistinguishedName::new();
        name.push(DnType::CommonName, "PhiBot Save relay");
        name.push(DnType::OrganizationName, "PhiBot Save");
        params.distinguished_name = name;
        params.is_ca = IsCa::Ca(BasicConstraints::Constrained(0));
        params.key_usages = vec![KeyUsagePurpose::KeyCertSign, KeyUsagePurpose::CrlSign];
        params.not_before = OffsetDateTime::now_utc() - time::Duration::days(1);
        params.not_after = OffsetDateTime::now_utc() + time::Duration::days(3650);
        // Not marked critical: the game's TLS library does not know the extension and would
        // refuse a certificate that insisted on it. Libraries that do know it enforce it anyway.
        params.custom_extensions = vec![CustomExtension::from_oid_content(
            &[2, 5, 29, 30],
            name_constraints(&PERMITTED),
        )];
        let cert = params.self_signed(&key)?;
        Ok(format!("{}{}", key.serialize_pem(), cert.pem()))
    }

    fn leaf(&self, host: &str) -> Result<CertifiedKey> {
        let key = KeyPair::generate()?;
        let mut params = CertificateParams::new(vec![host.to_string()])?;
        let mut name = DistinguishedName::new();
        name.push(DnType::CommonName, host);
        params.distinguished_name = name;
        params.not_before = OffsetDateTime::now_utc() - time::Duration::days(1);
        params.not_after = OffsetDateTime::now_utc() + time::Duration::days(365);
        params.key_usages = vec![KeyUsagePurpose::DigitalSignature];
        params.extended_key_usages = vec![ExtendedKeyUsagePurpose::ServerAuth];
        let cert = params.signed_by(&key, &self.issuer, &self.key)?;
        let signer = rustls::crypto::ring::sign::any_supported_type(&PrivateKeyDer::Pkcs8(
            PrivatePkcs8KeyDer::from(key.serialize_der()),
        ))?;
        Ok(CertifiedKey::new(vec![cert.der().clone()], signer))
    }
}

/// A certificate for each of the game's hosts, made when first asked for. Any other name gets
/// none, so a connection under it goes no further than the handshake.
struct Leaves {
    authority: Authority,
    made: Mutex<HashMap<String, (Instant, Arc<CertifiedKey>)>>,
}

impl std::fmt::Debug for Leaves {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Leaves")
    }
}

impl ResolvesServerCert for Leaves {
    fn resolve(&self, hello: ClientHello<'_>) -> Option<Arc<CertifiedKey>> {
        let host = hello.server_name()?.to_ascii_lowercase();
        if !HOSTS.contains(&host.as_str()) {
            return None;
        }
        let mut made = self.made.lock().ok()?;
        if let Some((at, leaf)) = made.get(&host) {
            if at.elapsed() < Duration::from_secs(30 * 86400) {
                return Some(leaf.clone());
            }
        }
        let leaf = Arc::new(self.authority.leaf(&host).ok()?);
        made.insert(host, (Instant::now(), leaf.clone()));
        Some(leaf)
    }
}

pub fn acceptor(authority: Authority) -> Result<TlsAcceptor> {
    let leaves = Arc::new(Leaves {
        authority,
        made: Mutex::new(HashMap::new()),
    });
    let mut config = rustls::ServerConfig::builder_with_provider(Arc::new(
        rustls::crypto::ring::default_provider(),
    ))
    .with_safe_default_protocol_versions()?
    .with_no_client_auth()
    .with_cert_resolver(leaves);
    config.alpn_protocols = vec![b"http/1.1".to_vec()];
    Ok(TlsAcceptor::from(Arc::new(config)))
}

/// Where requests go: the cloud-sync Worker.
pub struct Upstream {
    pub base: String,
    pub client: reqwest::Client,
    pub verbose: bool,
    pub relay_key_hash: Option<String>,
}

impl Upstream {
    pub fn new(base: &str, verbose: bool, relay_key_hash: Option<String>) -> Result<Self> {
        let client = reqwest::Client::builder()
            .redirect(reqwest::redirect::Policy::none())
            .no_proxy()
            .timeout(Duration::from_secs(30))
            .user_agent("cloud-sync-proxy")
            .build()?;
        Ok(Self {
            base: base.trim_end_matches('/').to_string(),
            client,
            verbose,
            relay_key_hash,
        })
    }
}

/// Per-peer identity & local /authorize rate limit attached to forwarded requests.
pub struct PeerContext {
    tag: String,
    proof: Option<String>,
    auth_window: Mutex<(Instant, u32)>,
}

const AUTHORIZE_LIMIT_PER_MINUTE: u32 = 20;

fn hex_lower(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

impl PeerContext {
    pub fn new(peer_key: &[u8; 32], relay_key_hash: Option<&str>) -> Self {
        let mut ctx = ring::digest::Context::new(&ring::digest::SHA256);
        ctx.update(b"peer:");
        ctx.update(peer_key);
        let tag = hex_lower(&ctx.finish().as_ref()[..8]);
        let proof = relay_key_hash.map(|hash| {
            let signing_key = hmac::Key::new(hmac::HMAC_SHA256, hash.as_bytes());
            hex_lower(hmac::sign(&signing_key, tag.as_bytes()).as_ref())
        });
        Self {
            tag,
            proof,
            auth_window: Mutex::new((Instant::now(), 0)),
        }
    }

    fn allow_authorize(&self) -> bool {
        let Ok(mut state) = self.auth_window.lock() else {
            return true;
        };
        if state.0.elapsed() >= Duration::from_secs(60) {
            state.0 = Instant::now();
            state.1 = 0;
        }
        if state.1 >= AUTHORIZE_LIMIT_PER_MINUTE {
            return false;
        }
        state.1 += 1;
        true
    }
}

/// LeanCloud's queries are JSON in the URL, which a web firewall in front of the Worker can take
/// for an attack and answer itself; the game then finds no cloud save and uploads a new one. The
/// Worker also takes a /1.1/ query packed into one parameter, which reads as nothing.
pub fn pack_query(path_and_query: &str) -> String {
    match path_and_query.split_once('?') {
        Some((path, query)) if path.starts_with("/1.1/") && !query.is_empty() => {
            format!("{path}?q64={}", URL_SAFE_NO_PAD.encode(query))
        }
        _ => path_and_query.to_string(),
    }
}

const MAX_BODY: usize = 4 * 1024 * 1024;
/// Headers that describe one connection, not the request or the answer.
const PER_CONNECTION: [&str; 9] = [
    "host",
    "connection",
    "keep-alive",
    "proxy-connection",
    "transfer-encoding",
    "content-length",
    "te",
    "upgrade",
    "expect",
];

fn plain(status: StatusCode, text: &'static str) -> Response<Full<Bytes>> {
    let mut out = Response::new(Full::new(Bytes::from_static(text.as_bytes())));
    *out.status_mut() = status;
    out
}

async fn forward(
    request: Request<Incoming>,
    upstream: &Upstream,
    host: &str,
    peer: &PeerContext,
) -> Response<Full<Bytes>> {
    let (parts, body) = request.into_parts();
    if parts.uri.path() == "/authorize" && !peer.allow_authorize() {
        return plain(
            StatusCode::TOO_MANY_REQUESTS,
            "too many sign-in attempts\n",
        );
    }
    let body = match tokio::time::timeout(
        Duration::from_secs(60),
        Limited::new(body, MAX_BODY).collect(),
    )
    .await
    {
        Ok(Ok(collected)) => collected.to_bytes(),
        Ok(Err(_)) => return plain(StatusCode::PAYLOAD_TOO_LARGE, "request too large\n"),
        Err(_) => return plain(StatusCode::REQUEST_TIMEOUT, "request body timed out\n"),
    };
    let path = parts
        .uri
        .path_and_query()
        .map(|p| p.as_str())
        .unwrap_or("/");
    let mut ask = upstream.client.request(
        parts.method.clone(),
        format!("{}{}", upstream.base, pack_query(path)),
    );
    for (name, value) in &parts.headers {
        let lower = name.as_str();
        if !PER_CONNECTION.contains(&lower) && !lower.starts_with("x-phi-") {
            ask = ask.header(name, value);
        }
    }
    ask = ask.header("x-phi-original-host", host);
    if let Some(proof) = &peer.proof {
        ask = ask
            .header("x-phi-relay-peer", &peer.tag)
            .header("x-phi-relay-proof", proof);
    }
    let mut answer = match ask.body(body).send().await {
        Ok(answer) => answer,
        Err(e) => {
            eprintln!(
                "upstream: {} {} failed: {}",
                parts.method,
                parts.uri.path(),
                e.without_url()
            );
            return plain(
                StatusCode::BAD_GATEWAY,
                "the save server could not be reached\n",
            );
        }
    };
    let status = answer.status();
    let headers = answer.headers().clone();
    let head = parts.method == Method::HEAD;
    let bytes = if head {
        Bytes::new()
    } else {
        if answer
            .content_length()
            .is_some_and(|len| len > MAX_BODY as u64)
        {
            return plain(
                StatusCode::BAD_GATEWAY,
                "the save server's answer was too large\n",
            );
        }
        let mut buf = BytesMut::new();
        loop {
            match answer.chunk().await {
                Ok(Some(chunk)) => {
                    if buf.len().saturating_add(chunk.len()) > MAX_BODY {
                        return plain(
                            StatusCode::BAD_GATEWAY,
                            "the save server's answer was too large\n",
                        );
                    }
                    buf.extend_from_slice(&chunk);
                }
                Ok(None) => break,
                Err(_) => {
                    return plain(
                        StatusCode::BAD_GATEWAY,
                        "the save server's answer was cut short\n",
                    );
                }
            }
        }
        buf.freeze()
    };
    if upstream.verbose {
        eprintln!(
            "{} {}{} -> {}",
            parts.method,
            host,
            parts.uri.path(),
            status.as_u16()
        );
    }
    let mut out = Response::new(Full::new(bytes));
    *out.status_mut() = status;
    for (name, value) in &headers {
        if !PER_CONNECTION.contains(&name.as_str()) || (head && name.as_str() == "content-length") {
            out.headers_mut().append(name, value.clone());
        }
    }
    out
}

/// One connection from a tunnel: TLS under the name it asked for, then HTTP/1.1 requests, each
/// passed to the Worker.
pub async fn serve<S>(
    stream: S,
    tls: TlsAcceptor,
    upstream: Arc<Upstream>,
    peer: Arc<PeerContext>,
) where
    S: AsyncRead + AsyncWrite + Unpin + Send + 'static,
{
    let Ok(Ok(stream)) = tokio::time::timeout(Duration::from_secs(20), tls.accept(stream)).await
    else {
        return; // no certificate for that name, or the device does not trust the authority
    };
    let Some(host) = stream
        .get_ref()
        .1
        .server_name()
        .map(str::to_ascii_lowercase)
    else {
        return;
    };
    let service = service_fn(move |request| {
        let upstream = upstream.clone();
        let host = host.clone();
        let peer = peer.clone();
        async move { Ok::<_, Infallible>(forward(request, &upstream, &host, &peer).await) }
    });
    let _ = hyper::server::conn::http1::Builder::new()
        .timer(TokioTimer::new())
        .header_read_timeout(Duration::from_secs(20))
        .serve_connection(TokioIo::new(stream), service)
        .await;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_leancloud_query_is_packed_and_nothing_else_is() {
        let packed = pack_query("/1.1/classes/_GameSave?where=%7B%22user%22%7D&limit=100");
        let (path, q64) = packed.split_once("?q64=").unwrap();
        assert_eq!(path, "/1.1/classes/_GameSave");
        assert_eq!(
            URL_SAFE_NO_PAD.decode(q64).unwrap(),
            b"where=%7B%22user%22%7D&limit=100"
        );
        for same in [
            "/1.1/users/me",
            "/authorize?client_id=x",
            "/account/profile/v1?client_id=x",
            "/1.1/date?",
        ] {
            assert_eq!(pack_query(same), same);
        }
    }

    #[test]
    fn name_constraints_permit_taptaps_two_domains() {
        let ext = name_constraints(&PERMITTED);
        // SEQUENCE { [0] { SEQUENCE { dNSName "taptap.cn" }, SEQUENCE { dNSName "tapapis.cn" } } }
        assert_eq!(&ext[..4], &[0x30, 29, 0xa0, 27]);
        assert_eq!(&ext[4..8], &[0x30, 11, 0x82, 9]);
        assert_eq!(&ext[8..17], b"taptap.cn");
        assert_eq!(&ext[21..31], b"tapapis.cn");
    }

    #[test]
    fn a_generated_authority_loads_back_and_signs_for_the_games_hosts() {
        let pem = Authority::generate().unwrap();
        let authority = Authority::from_pem(&pem).unwrap();
        assert!(authority
            .cert_pem
            .starts_with("-----BEGIN CERTIFICATE-----"));
        assert!(authority.leaf("open.tapapis.cn").is_ok());
    }
}
