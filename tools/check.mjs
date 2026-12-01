// Yeah. Written by Claude.

// Checks a cloud-sync-proxy from outside, the way a player's phone meets it: brings up a WireGuard
// tunnel from a profile, asks the proxy's resolver for the game's hosts, and sends one request to
// the proxy under a TapTap name. Passing shows that the UDP port is open, that the profile's keys
// are let in, that the proxy's certificate is accepted for that name, that the Worker answers a
// save listing, and that nothing else is carried. Needs no WireGuard install and no root.
//
//   node tools/check.mjs --profile tunnel.conf [--ca data/ca.crt] [--host address]
//
// The profile is one from the web UI's device page (either form), or from `cloud-sync-proxy peer`.
// A profile whose time is up gets no answer, which is how to see that tunnels end. Checking a
// tunnel a phone is using takes it over for a moment.

import { createCipheriv, createDecipheriv, createHash, createPrivateKey, createPublicKey, diffieHellman, randomBytes } from 'node:crypto';
import { createSocket } from 'node:dgram';
import { readFileSync } from 'node:fs';
import { Duplex } from 'node:stream';
import { connect as tlsConnect } from 'node:tls';

const args = Object.fromEntries(
  process.argv.slice(2).flatMap((a, i, all) => (a.startsWith('--') ? [[a.slice(2), all[i + 1] && !all[i + 1].startsWith('--') ? all[i + 1] : 'true']] : [])),
);
if (!args.profile) {
  console.error('usage: node tools/check.mjs --profile tunnel.conf [--ca data/ca.crt] [--host address]');
  process.exit(2);
}
const ca = readFileSync(args.ca ?? 'data/ca.crt');
const profileText = readFileSync(args.profile, 'utf8');
const field = (name) => profileText.match(new RegExp(`^${name}\\s*=\\s*(\\S+)`, 'm'))?.[1];
const endpoint = field('Endpoint') ?? '';
const slot = { port: Number(endpoint.slice(endpoint.lastIndexOf(':') + 1)), clientKey: field('PrivateKey'), serverPublicKey: field('PublicKey') };
const host = args.host ?? endpoint.slice(0, endpoint.lastIndexOf(':'));
if (!slot.port || !slot.clientKey || !slot.serverPublicKey) {
  console.error('That file is not a WireGuard profile.');
  process.exit(2);
}
const GAME_HOSTS = ['rak3ffdi.cloud.tds1.tapapis.cn', 'accounts.taptap.cn', 'accounts.tapapis.cn', 'open.tapapis.cn'];
const RELAY_ADDRESS = '10.0.0.80';
// The game's save listing: LeanCloud JSON in the query, which a web firewall in front of the Worker can take for an attack.
const LISTING = `/1.1/date?where=${encodeURIComponent('{"user":{"__type":"Pointer","className":"_User","objectId":"0123456789abcdef01234567"}}')}`;

// ---- BLAKE2s (RFC 7693). Node has the plain hash; WireGuard's mac1 needs the keyed, 16-byte form.
const IV = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const SIGMA = [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
  [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
  [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
  [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
  [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
  [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
  [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
  [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
  [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
  [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];
function blake2s(data, outLength = 32, key = Buffer.alloc(0)) {
  const h = Uint32Array.from(IV);
  h[0] ^= 0x01010000 ^ (key.length << 8) ^ outLength;
  const input = key.length ? Buffer.concat([key, Buffer.alloc(64 - key.length), data]) : data;
  const v = new Uint32Array(16);
  const m = new Uint32Array(16);
  const rotr = (x, n) => (x >>> n) | (x << (32 - n));
  const mix = (a, b, c, d, x, y) => {
    v[a] = v[a] + v[b] + x;
    v[d] = rotr(v[d] ^ v[a], 16);
    v[c] = v[c] + v[d];
    v[b] = rotr(v[b] ^ v[c], 12);
    v[a] = v[a] + v[b] + y;
    v[d] = rotr(v[d] ^ v[a], 8);
    v[c] = v[c] + v[d];
    v[b] = rotr(v[b] ^ v[c], 7);
  };
  const compress = (block, bytesSoFar, last) => {
    for (let i = 0; i < 16; i++) m[i] = block.readUInt32LE(i * 4);
    v.set(h);
    v.set(IV, 8);
    v[12] ^= bytesSoFar;
    if (last) v[14] = ~v[14];
    for (const s of SIGMA) {
      mix(0, 4, 8, 12, m[s[0]], m[s[1]]);
      mix(1, 5, 9, 13, m[s[2]], m[s[3]]);
      mix(2, 6, 10, 14, m[s[4]], m[s[5]]);
      mix(3, 7, 11, 15, m[s[6]], m[s[7]]);
      mix(0, 5, 10, 15, m[s[8]], m[s[9]]);
      mix(1, 6, 11, 12, m[s[10]], m[s[11]]);
      mix(2, 7, 8, 13, m[s[12]], m[s[13]]);
      mix(3, 4, 9, 14, m[s[14]], m[s[15]]);
    }
    for (let i = 0; i < 8; i++) h[i] ^= v[i] ^ v[i + 8];
  };
  let offset = 0;
  for (; input.length - offset > 64; offset += 64) compress(input.subarray(offset, offset + 64), offset + 64, false);
  const tail = Buffer.alloc(64);
  input.copy(tail, 0, offset);
  compress(tail, input.length, true);
  const out = Buffer.alloc(32);
  h.forEach((word, i) => out.writeUInt32LE(word, i * 4));
  return out.subarray(0, outLength);
}
for (const sample of [Buffer.alloc(0), Buffer.from('abc'), randomBytes(64), randomBytes(200)]) {
  if (!blake2s(sample).equals(createHash('blake2s256').update(sample).digest())) throw new Error('BLAKE2s self-check failed');
}

// ---- WireGuard's building blocks (Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s)
const hash = (...parts) => createHash('blake2s256').update(Buffer.concat(parts)).digest();
function hmac(key, data) {
  const block = Buffer.alloc(64);
  key.copy(block);
  return hash(Buffer.from(block.map((b) => b ^ 0x5c)), hash(Buffer.from(block.map((b) => b ^ 0x36)), data));
}
function kdf(key, input, count) {
  const prk = hmac(key, input);
  const out = [];
  for (let i = 1; i <= count; i++) out.push(hmac(prk, Buffer.concat([out.at(-1) ?? Buffer.alloc(0), Buffer.from([i])])));
  return out;
}
const PKCS8 = Buffer.from('302e020100300506032b656e04220420', 'hex');
const SPKI = Buffer.from('302a300506032b656e032100', 'hex');
const privateKey = (raw) => createPrivateKey({ key: Buffer.concat([PKCS8, raw]), format: 'der', type: 'pkcs8' });
const publicOf = (raw) => createPublicKey(privateKey(raw)).export({ format: 'der', type: 'spki' }).subarray(-32);
const dh = (rawPrivate, rawPublic) =>
  diffieHellman({ privateKey: privateKey(rawPrivate), publicKey: createPublicKey({ key: Buffer.concat([SPKI, rawPublic]), format: 'der', type: 'spki' }) });
const nonce = (counter) => {
  const n = Buffer.alloc(12);
  n.writeBigUInt64LE(BigInt(counter), 4);
  return n;
};
function seal(key, counter, plain, associated) {
  const c = createCipheriv('chacha20-poly1305', key, nonce(counter), { authTagLength: 16 });
  c.setAAD(associated, { plaintextLength: plain.length });
  return Buffer.concat([c.update(plain), c.final(), c.getAuthTag()]);
}
function open(key, counter, sealed, associated) {
  const d = createDecipheriv('chacha20-poly1305', key, nonce(counter), { authTagLength: 16 });
  d.setAAD(associated, { plaintextLength: sealed.length - 16 });
  d.setAuthTag(sealed.subarray(-16));
  return Buffer.concat([d.update(sealed.subarray(0, -16)), d.final()]);
}
const NONE = Buffer.alloc(0);

// ---- the tunnel
const clientKey = Buffer.from(slot.clientKey, 'base64');
const serverPublic = Buffer.from(slot.serverPublicKey, 'base64');
const sock = createSocket('udp4');
const messages = new Set(); // listeners for datagrams from the relay
const packets = new Set(); // listeners for IP packets that came out of the tunnel
sock.on('message', (message) => messages.forEach((l) => l(message)));
sock.on('error', () => {});
/** The first thing `pick` returns a value for, or null after `ms`. */
const waitFor = (set, pick, ms) =>
  new Promise((done) => {
    const finish = (value) => {
      clearTimeout(timer);
      set.delete(listener);
      done(value);
    };
    const listener = (item) => {
      let value;
      try {
        value = pick(item);
      } catch {
        // not ours
      }
      if (value !== undefined) finish(value);
    };
    const timer = setTimeout(() => finish(null), ms);
    set.add(listener);
  });
const send = (message) => new Promise((done) => sock.send(message, slot.port, host, () => done()));

async function handshake() {
  const me = randomBytes(4).readUInt32LE();
  const ephemeral = randomBytes(32);
  ephemeral[0] &= 248;
  ephemeral[31] = (ephemeral[31] & 127) | 64;
  const ephemeralPublic = publicOf(ephemeral);
  let chain = hash(Buffer.from('Noise_IKpsk2_25519_ChaChaPoly_BLAKE2s'));
  let h = hash(hash(chain, Buffer.from('WireGuard v1 zx2c4 Jason@zx2c4.com')), serverPublic);
  let key;
  [chain] = kdf(chain, ephemeralPublic, 1);
  h = hash(h, ephemeralPublic);
  [chain, key] = kdf(chain, dh(ephemeral, serverPublic), 2);
  const sealedStatic = seal(key, 0, publicOf(clientKey), h);
  h = hash(h, sealedStatic);
  [chain, key] = kdf(chain, dh(clientKey, serverPublic), 2);
  const now = Date.now();
  const stamp = Buffer.alloc(12); // TAI64N
  stamp.writeBigUInt64BE(0x400000000000000an + BigInt(Math.floor(now / 1000)));
  stamp.writeUInt32BE((now % 1000) * 1e6, 8);
  const sealedStamp = seal(key, 0, stamp, h);
  h = hash(h, sealedStamp);
  const first = Buffer.alloc(148);
  first.writeUInt32LE(1, 0);
  first.writeUInt32LE(me, 4);
  ephemeralPublic.copy(first, 8);
  sealedStatic.copy(first, 40);
  sealedStamp.copy(first, 88);
  blake2s(first.subarray(0, 116), 16, hash(Buffer.from('mac1----'), serverPublic)).copy(first, 116);

  const answer = waitFor(messages, (m) => (m.length === 92 && m.readUInt32LE(0) === 2 && m.readUInt32LE(8) === me ? m : undefined), 3000);
  await send(first);
  const reply = await answer;
  if (!reply) return null;
  const theirEphemeral = reply.subarray(12, 44);
  [chain] = kdf(chain, theirEphemeral, 1);
  h = hash(h, theirEphemeral);
  [chain] = kdf(chain, dh(ephemeral, theirEphemeral), 1);
  [chain] = kdf(chain, dh(clientKey, theirEphemeral), 1);
  let tau;
  [chain, tau, key] = kdf(chain, Buffer.alloc(32), 3);
  h = hash(h, tau);
  open(key, 0, reply.subarray(44, 60), h); // throws unless the relay holds this tunnel's key
  const [sending, receiving] = kdf(chain, NONE, 2);
  messages.add((m) => {
    if (m.length < 32 || m.readUInt32LE(0) !== 4 || m.readUInt32LE(4) !== me) return;
    let packet;
    try {
      packet = open(receiving, m.readBigUInt64LE(8), m.subarray(16), NONE);
    } catch {
      return;
    }
    // Shorter than a header is a keepalive; the length field drops WireGuard's padding.
    if (packet.length >= 20 && packet[0] >> 4 === 4) packets.forEach((l) => l(packet.subarray(0, packet.readUInt16BE(2))));
  });
  return { them: reply.readUInt32LE(4), sending, sent: 0 };
}
function sendPacket(tunnel, packet) {
  const padded = Buffer.alloc(Math.ceil(packet.length / 16) * 16);
  packet.copy(padded);
  const counter = tunnel.sent++;
  const head = Buffer.alloc(16);
  head.writeUInt32LE(4, 0);
  head.writeUInt32LE(tunnel.them, 4);
  head.writeBigUInt64LE(BigInt(counter), 8);
  return send(Buffer.concat([head, seal(tunnel.sending, counter, padded, NONE)]));
}

// ---- IPv4 from this end of the tunnel
const ME = Buffer.from([10, 0, 0, 1]);
const address = (dotted) => Buffer.from(dotted.split('.').map(Number));
function checksum(bytes) {
  let sum = 0;
  for (let i = 0; i < bytes.length; i += 2) sum += (bytes[i] << 8) | (bytes[i + 1] ?? 0);
  while (sum >> 16) sum = (sum & 0xffff) + (sum >> 16);
  return ~sum & 0xffff;
}
let packetCount = 0;
/** `body` is a UDP datagram or a TCP segment, with room for its checksum at `checksumAt`. */
function ipv4(protocol, to, body, checksumAt) {
  body.writeUInt16BE(0, checksumAt);
  body.writeUInt16BE(checksum(Buffer.concat([ME, to, Buffer.from([0, protocol, body.length >> 8, body.length & 255]), body])) || 0xffff, checksumAt);
  const ip = Buffer.alloc(20);
  ip[0] = 0x45;
  ip.writeUInt16BE(20 + body.length, 2);
  ip.writeUInt16BE(packetCount++ & 0xffff, 4);
  ip[6] = 0x40;
  ip[8] = 64;
  ip[9] = protocol;
  ME.copy(ip, 12);
  to.copy(ip, 16);
  ip.writeUInt16BE(checksum(ip), 10);
  return Buffer.concat([ip, body]);
}

// ---- a name, asked of the relay's resolver
/** The A records in a DNS answer to question `id`, when `packet` carries one. */
function addresses(packet, id) {
  if (packet.length < 40 || packet[9] !== 17) return undefined;
  const dns = packet.subarray((packet[0] & 15) * 4 + 8);
  if (dns.readUInt16BE(0) !== id) return undefined;
  let at = 12;
  const skipName = () => {
    while (dns[at] && (dns[at] & 0xc0) !== 0xc0) at += dns[at] + 1;
    at += dns[at] ? 2 : 1;
  };
  for (let i = dns.readUInt16BE(4); i > 0; i--) {
    skipName();
    at += 4;
  }
  const found = [];
  for (let i = dns.readUInt16BE(6); i > 0; i--) {
    skipName();
    const type = dns.readUInt16BE(at);
    const length = dns.readUInt16BE(at + 8);
    if (type === 1 && length === 4) found.push([...dns.subarray(at + 10, at + 14)].join('.'));
    at += 10 + length;
  }
  return found;
}
async function lookUp(tunnel, name) {
  const id = randomBytes(2).readUInt16BE();
  const labels = name.split('.').flatMap((label) => [label.length, ...Buffer.from(label)]);
  const dns = Buffer.from([id >> 8, id & 255, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, ...labels, 0, 0, 1, 0, 1]);
  const udp = Buffer.alloc(8 + dns.length);
  udp.writeUInt16BE(40000 + (id % 20000), 0);
  udp.writeUInt16BE(53, 2);
  udp.writeUInt16BE(udp.length, 4);
  dns.copy(udp, 8);
  const answer = waitFor(packets, (packet) => addresses(packet, id), 5000);
  await sendPacket(tunnel, ipv4(17, address('10.0.0.53'), udp, 6));
  return answer;
}

// ---- a connection to the relay: just enough TCP for one short exchange (nothing is sent twice)
class Connection extends Duplex {
  constructor(tunnel, to, port) {
    super();
    this.tunnel = tunnel;
    this.to = address(to);
    this.port = port;
    this.local = 40000 + (randomBytes(2).readUInt16BE() % 20000);
    this.sequence = randomBytes(4).readUInt32LE();
    this.received = 0;
    this.established = false;
    this.listener = (packet) => this.receive(packet);
    packets.add(this.listener);
    this.segment(0x02, Buffer.from([2, 4, 0x04, 0xb0])); // SYN, offering segments of up to 1200 bytes
    this.sequence = (this.sequence + 1) >>> 0;
  }
  segment(flags, options = NONE, data = NONE) {
    const tcp = Buffer.alloc(20 + options.length + data.length);
    tcp.writeUInt16BE(this.local, 0);
    tcp.writeUInt16BE(this.port, 2);
    tcp.writeUInt32BE(this.sequence, 4);
    tcp.writeUInt32BE(this.received, 8);
    tcp[12] = ((20 + options.length) / 4) << 4;
    tcp[13] = flags;
    tcp.writeUInt16BE(65535, 14);
    options.copy(tcp, 20);
    data.copy(tcp, 20 + options.length);
    return sendPacket(this.tunnel, ipv4(6, this.to, tcp, 16));
  }
  receive(packet) {
    if (packet[9] !== 6) return;
    const tcp = packet.subarray((packet[0] & 15) * 4);
    if (tcp.length < 20 || tcp.readUInt16BE(0) !== this.port || tcp.readUInt16BE(2) !== this.local) return;
    const flags = tcp[13];
    const sequence = tcp.readUInt32BE(4);
    const data = tcp.subarray((tcp[12] >> 4) * 4);
    if (flags & 0x04) {
      this.destroy(new Error('connection reset'));
    } else if (!this.established) {
      if ((flags & 0x12) !== 0x12) return;
      this.received = (sequence + 1) >>> 0;
      this.established = true;
      this.segment(0x10);
      this.emit('established');
    } else if (sequence !== this.received) {
      this.segment(0x10); // out of order: say again how far we have got
    } else if (data.length || flags & 0x01) {
      this.received = (this.received + data.length + (flags & 0x01)) >>> 0;
      this.segment(0x10);
      if (data.length) this.push(Buffer.from(data));
      if (flags & 0x01) this.push(null);
    }
  }
  _read() {}
  _write(chunk, _encoding, done) {
    const go = async () => {
      for (let at = 0; at < chunk.length; at += 1200) {
        const part = chunk.subarray(at, at + 1200);
        await this.segment(0x18, NONE, part);
        this.sequence = (this.sequence + part.length) >>> 0;
      }
    };
    (this.established ? go() : new Promise((ready) => this.once('established', ready)).then(go)).then(() => done(), done);
  }
  _final(done) {
    if (!this.established) return done();
    this.segment(0x11).then(() => {
      this.sequence = (this.sequence + 1) >>> 0;
      done();
    });
  }
  _destroy(error, done) {
    packets.delete(this.listener);
    done(error);
  }
}

/** GET `path` over TLS at the relay's address under `name`: the status and body, or why there was none. */
function request(tunnel, name, path) {
  return new Promise((done) => {
    const connection = new Connection(tunnel, RELAY_ADDRESS, 443);
    const socket = tlsConnect({ socket: connection, servername: name, ca, ALPNProtocols: ['http/1.1'] });
    let text = '';
    let finished = false;
    const finish = (error) => {
      if (finished) return;
      finished = true;
      clearTimeout(timer);
      socket.destroy();
      connection.destroy();
      const status = Number(text.match(/^HTTP\/1\.[01] (\d{3})/)?.[1] ?? 0);
      done({ status, body: text.slice(text.indexOf('\r\n\r\n') + 4).trim(), error: status ? undefined : (error?.message ?? 'closed without an answer') });
    };
    const timer = setTimeout(() => finish(new Error('no answer in 10 s')), 10000);
    socket.once('secureConnect', () => socket.write(`GET ${path} HTTP/1.1\r\nHost: ${name}\r\nUser-Agent: phibot-relay-check\r\nAccept: */*\r\nConnection: close\r\n\r\n`));
    socket.on('data', (d) => {
      text += d;
      const end = text.indexOf('\r\n\r\n');
      if (end >= 0 && Buffer.byteLength(text.slice(end + 4)) >= Number(text.slice(0, end).match(/\r\ncontent-length: *(\d+)/i)?.[1] ?? NaN)) finish();
    });
    socket.once('end', () => finish());
    socket.once('close', () => finish());
    socket.once('error', finish);
    connection.once('error', finish);
  });
}

const started = Date.now();
let tunnel = null;
for (let attempt = 0; attempt < 3 && !tunnel; attempt++) tunnel = await handshake();
if (!tunnel) {
  console.log(`${host}:${slot.port}  no answer. UDP ${slot.port} is closed on the way to the server, the proxy is not running there, or this tunnel's time is up.`);
  sock.close();
  process.exit(1);
}
console.log(`${host}:${slot.port}  tunnel up (${Date.now() - started} ms)`);
let ok = true;
const report = (good, line) => {
  ok &&= Boolean(good);
  console.log(`  ${good ? 'ok ' : 'BAD'} ${line}`);
};
for (const name of [...GAME_HOSTS, 'example.com']) {
  const found = (await lookUp(tunnel, name)) ?? (await lookUp(tunnel, name)); // once more: this client sends nothing twice by itself
  const game = GAME_HOSTS.includes(name);
  report(
    found && (game ? found.length === 1 && found[0] === RELAY_ADDRESS : found.length > 0 && !found.includes(RELAY_ADDRESS)),
    `${name} resolves to ${found ? found.join(', ') || '(no address)' : '(no answer)'}${game ? '' : '   (any other name resolves as usual)'}`,
  );
}
const once = await request(tunnel, GAME_HOSTS[0], LISTING);
const listing = once.status ? once : await request(tunnel, GAME_HOSTS[0], LISTING);
report(
  listing.status === 200,
  listing.status === 200
    ? `a save listing sent to ${GAME_HOSTS[0]} reaches the Worker: 200, certificate accepted`
    : listing.status
      ? `a save listing sent to ${GAME_HOSTS[0]} came back ${listing.status}${listing.status === 403 ? ': a firewall in front of the Worker is blocking it' : ''}`
      : `no answer from ${GAME_HOSTS[0]} through the proxy: ${listing.error}`,
);
const other = await request(tunnel, 'example.com', '/');
report(!other.status, other.status ? `example.com was carried by the proxy (${other.status})` : `example.com is not carried (${other.error})`);
sock.close();
process.exit(ok ? 0 : 1);
