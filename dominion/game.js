// Dominion — real-world 3D grand strategy (original game code)
import * as THREE from 'three';
import { MapControls } from 'three/addons/controls/MapControls.js';
import { mergeGeometries } from 'three/addons/utils/BufferGeometryUtils.js';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';
import * as topojson from 'https://cdn.jsdelivr.net/npm/topojson-client@3.1.0/+esm';

const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
let seed = (Math.random() * 2 ** 31) | 0;
const rnd = () => { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
const fmt = n => { n = Math.max(0, n); return n >= 1e6 ? (n / 1e6).toFixed(1) + 'M' : n >= 1e4 ? (n / 1e3).toFixed(0) + 'k' : n >= 1e3 ? (n / 1e3).toFixed(1) + 'k' : Math.floor(n) + ''; };
const money = n => '$' + fmt(n);
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const css = c => `rgb(${c[0] | 0},${c[1] | 0},${c[2] | 0})`;
const hsl = (h, s, l) => { s /= 100; l /= 100; const k = n => (n + h / 30) % 12, a = s * Math.min(l, 1 - l), f = n => l - a * Math.max(-1, Math.min(k(n) - 3, 9 - k(n), 1)); return [f(0) * 255 | 0, f(8) * 255 | 0, f(4) * 255 | 0]; };
// 5-colour palette
const PAL = { ink: [27, 38, 59], teal: [42, 157, 143], gold: [233, 196, 106], coral: [231, 111, 81], ivory: [241, 250, 238] };
const PACTS = ['Iron Pact', 'Northern Accord', 'Sun Coalition', 'Free League', 'Crimson Union', 'Azure Concord', 'Stone Covenant', 'Silver Alliance', 'Meridian Bloc', 'Harbor League', 'Eastern Compact', 'Southern Cross Pact', 'Granite League', 'Tidewater Union', 'Highland Accord', 'Amber Coalition', 'Steppe Union', 'Ocean Concord', 'Cedar Pact', 'Delta League', 'Polar Accord', 'Equator Bloc', 'Summit Alliance', 'Lantern Union'];

// ---------------- maps ----------------
const MAPS = {
  world: { name: 'World', lon: [-169, 191], lat: [-56, 78], tiles: 165000, minT: 22, wrap: true },
  europe: { name: 'Europe', lon: [-25, 46], lat: [34, 71.5], tiles: 140000, minT: 14 },
  americas: { name: 'Americas', lon: [-170, -30], lat: [-56, 74], tiles: 150000, minT: 14 },
  asia: { name: 'Asia', lon: [25, 150], lat: [-11, 62], tiles: 150000, minT: 14 },
  africa: { name: 'Africa', lon: [-19, 55], lat: [-36, 38], tiles: 130000, minT: 14 },
};
const cfg = { map: 'world', diff: 1, win: 0.6, amax: 6 };
const AMX = () => cfg.amax;
const DIFF = [{ inc: .75, agg: .5, think: 1.4, eco: .8 }, { inc: 1, agg: .75, think: 1, eco: 1 }, { inc: 1.2, agg: 1, think: .75, eco: 1.25 }];
let FEATURES = null;
async function loadWorld() {
  const r = await fetch('https://cdn.jsdelivr.net/npm/world-atlas@2.0.2/countries-50m.json'); const topo = await r.json();
  FEATURES = topojson.feature(topo, topo.objects.countries).features.filter(f => f.properties && f.properties.name && f.properties.name !== 'Antarctica');
}

// ---------------- state ----------------
let wgt, W, H, N, owner, terr, tileH, distC, landTotal, defMul, protOwner, bAt, wcomp, wsize, latOf, country, mapM;
let nat = [], atk = [], bld = [], missiles = [], alliances = [], ships = [], links = [], netEdges = [], frontEv = [];
let rel, tie, warT, me = -1, state = 'boot', time = 0, cease = 30, speed = 1, paused = false;
let adj = [], cent = [], mode = null, sel = null, panel = null, lastPropose = 0, startTiles = 0, attacked = false;
const TIE = { DIP: 1, TRADE: 2, MIL: 4 };
const tx = i => i % W, ty = i => (i / W) | 0;
const dist = (i, j) => Math.hypot(tx(i) - tx(j), ty(i) - ty(j));

// ---------------- noise ----------------
function noise2() {
  const P = 256, g = new Float32Array(P * P); for (let i = 0; i < g.length; i++) g[i] = rnd(); const sm = t => t * t * (3 - 2 * t);
  return (x, y) => { const xi = Math.floor(x), yi = Math.floor(y), xf = sm(x - xi), yf = sm(y - yi), a = g[(yi & 255) * P + (xi & 255)], b = g[(yi & 255) * P + ((xi + 1) & 255)], c = g[((yi + 1) & 255) * P + (xi & 255)], d = g[((yi + 1) & 255) * P + ((xi + 1) & 255)]; return a + (b - a) * xf + (c - a) * yf + (a - b - c + d) * xf * yf; };
}
// ---------------- map generation from real borders ----------------
function genMap(key) {
  const M = mapM = MAPS[key]; const merc = lat => Math.log(Math.tan(Math.PI / 4 + clamp(lat, -84, 84) * Math.PI / 360));
  const y0 = merc(M.lat[0]), y1 = merc(M.lat[1]), aspect = ((M.lon[1] - M.lon[0]) * Math.PI / 180) / (y1 - y0);
  W = Math.round(Math.sqrt(M.tiles * aspect)); H = Math.round(M.tiles / W); N = W * H;
  const proj = (lon, lat) => { if (M.wrap && lon < M.lon[0]) lon += 360; return [(lon - M.lon[0]) / (M.lon[1] - M.lon[0]) * W, (y1 - merc(lat)) / (y1 - y0) * H]; };
  latOf = y => { const m = y1 - (y + .5) / H * (y1 - y0); return (2 * Math.atan(Math.exp(m)) - Math.PI / 2) * 180 / Math.PI; };
  const cv = document.createElement('canvas'); cv.width = W; cv.height = H; const cx = cv.getContext('2d', { willReadFrequently: true });
  const path = f => { cx.beginPath(); const g = f.geometry; const polys = g.type === 'Polygon' ? [g.coordinates] : g.type === 'MultiPolygon' ? g.coordinates : [];
    for (const poly of polys) for (const ring of poly) { ring.forEach((p, k) => { const q = proj(p[0], p[1]); k ? cx.lineTo(q[0], q[1]) : cx.moveTo(q[0], q[1]); }); cx.closePath(); } };
  cx.fillStyle = '#000'; cx.fillRect(0, 0, W, H); cx.fillStyle = '#fff'; for (const f of FEATURES) { path(f); cx.fill('evenodd'); }
  const land = cx.getImageData(0, 0, W, H).data;
  cx.fillStyle = '#000'; cx.fillRect(0, 0, W, H);
  const enc = k => [(k + 1) & 255, ((k + 1) >> 8) & 255, ((k + 1) * 97 + 31) & 255];
  FEATURES.forEach((f, k) => { const c = enc(k); cx.fillStyle = `rgb(${c[0]},${c[1]},${c[2]})`; path(f); cx.fill('evenodd'); });
  const idd = cx.getImageData(0, 0, W, H).data;
  country = new Int16Array(N).fill(-2); const q = new Int32Array(N); let qt = 0;
  for (let i = 0; i < N; i++) {
    if (land[i * 4] < 128) continue; const r = idd[i * 4], g = idd[i * 4 + 1], b = idd[i * 4 + 2], id = r + (g << 8);
    if (id > 0 && id <= FEATURES.length && b === ((id * 97 + 31) & 255)) { country[i] = id - 1; q[qt++] = i; } else country[i] = -3;
  }
  let qh = 0; while (qh < qt) { const k = q[qh++], x = k % W; for (const j of [k - W, k + W, x > 0 ? k - 1 : -1, x < W - 1 ? k + 1 : -1]) if (j >= 0 && j < N && country[j] === -3) { country[j] = country[k]; q[qt++] = j; } }
  for (let i = 0; i < N; i++) if (country[i] === -3) country[i] = -2;
  // drop tiny islands (< 6 tiles) to keep the board clean
  const comp = new Int32Array(N).fill(-1); let cid = 0;
  for (let i = 0; i < N; i++) { if (country[i] < 0 || comp[i] >= 0) continue; let h = 0, t = 0; q[t++] = i; comp[i] = cid; while (h < t) { const k = q[h++], x = k % W; for (const j of [k - W, k + W, x > 0 ? k - 1 : -1, x < W - 1 ? k + 1 : -1]) if (j >= 0 && j < N && country[j] >= 0 && comp[j] < 0) { comp[j] = cid; q[t++] = j; } } if (t < 6) for (let z = 0; z < t; z++) country[q[z]] = -2; cid++; }
  owner = new Int16Array(N); terr = new Uint8Array(N); tileH = new Float32Array(N); distC = new Float32Array(N);
  defMul = new Float32Array(N).fill(1); protOwner = new Int16Array(N).fill(-9); bAt = new Int32Array(N).fill(-1);
  landTotal = 0; for (let i = 0; i < N; i++) { owner[i] = country[i] >= 0 ? -1 : -2; if (owner[i] === -1) landTotal++; }
  // distance to coast (land: positive, water: negative)
  distC.fill(1e9); qt = 0; qh = 0;
  for (let i = 0; i < N; i++) { const x = i % W; const L = owner[i] !== -2; let edge = false; for (const j of [i - W, i + W, x > 0 ? i - 1 : -1, x < W - 1 ? i + 1 : -1]) if (j >= 0 && j < N && (owner[j] !== -2) !== L) edge = true; if (edge) { distC[i] = 0; q[qt++] = i; } }
  while (qh < qt) { const k = q[qh++], x = k % W, L = owner[k] !== -2; for (const j of [k - W, k + W, x > 0 ? k - 1 : -1, x < W - 1 ? k + 1 : -1]) if (j >= 0 && j < N && (owner[j] !== -2) === L && distC[j] > distC[k] + 1) { distC[j] = distC[k] + 1; q[qt++] = j; } }
  // water components (for ports & fleets)
  wcomp = new Int32Array(N).fill(-1); wsize = []; cid = 0;
  for (let i = 0; i < N; i++) { if (owner[i] !== -2 || wcomp[i] >= 0) continue; let h = 0, t = 0; q[t++] = i; wcomp[i] = cid; while (h < t) { const k = q[h++], x = k % W; for (const j of [k - W, k + W, x > 0 ? k - 1 : -1, x < W - 1 ? k + 1 : -1]) if (j >= 0 && j < N && owner[j] === -2 && wcomp[j] < 0) { wcomp[j] = cid; q[t++] = j; } } wsize.push(t); cid++; }
  wgt = new Float32Array(N); for (let y = 0; y < H; y++) { const c = Math.cos(latOf(y) * Math.PI / 180), w = Math.max(.12, c * c * c); for (let x = 0; x < W; x++) wgt[y * W + x] = w; }
  // relief
  const n1 = noise2(), n2 = noise2(), n3 = noise2(), sc = 900 / W;
  for (let i = 0; i < N; i++) {
    const x = i % W, y = (i / W) | 0;
    if (owner[i] === -2) { tileH[i] = -0.5 - Math.min(14, distC[i]) * .14; continue; }
    let v = 0, a = 1, f = .012 * W / 120 * sc, t = 0; for (let o = 0; o < 4; o++) { v += n1(x * f / sc * .09 + o * 9, y * f / sc * .09 + o * 5) * a; t += a; a *= .5; f *= 2.1; } v /= t;
    const ridge = 1 - Math.abs(n2(x * .06, y * .06) * 2 - 1), mtn = Math.pow(Math.max(0, ridge - .62) / .38, 2) * (v > .55 ? 1 : .25);
    const inland = Math.min(1, distC[i] / 7);
    tileH[i] = .3 + inland * (.6 + v * 2.2) + mtn * 3.6 * inland;
    if (mtn > .4) terr[i] = 1;
  }
}

// ---------------- nations, diplomacy ----------------
function mkNation(name, col, isMe, tiles) { return { id: nat.length, name, col, troops: 120 + tiles * 2.2, money: Math.min(2200, 300 + tiles * .3), tiles: 0, wt: 0, alive: true, me: isMe, next: 2 + rnd() * 3, eco: 3 + rnd() * 3, dip: 4 + rnd() * 4, nav: 8 + rnd() * 8, kills: 0, peak: 0, pers: rnd() * 30 - 15, mInc: 0, pInc: 0, pop: 0, sample: [], coast: [], labelT: -1 }; }
const NN = () => nat.length;
const R = (a, b) => rel[a * NN() + b];
const addRel = (a, b, v) => { const n = NN(); const r = clamp(rel[a * n + b] + v, -100, 100); rel[a * n + b] = r; rel[b * n + a] = r; };
const hasTie = (a, b, t) => (tie[a * NN() + b] & t) !== 0;
const setTie = (a, b, t, on) => { const n = NN(); if (on) { tie[a * n + b] |= t; tie[b * n + a] |= t; } else { tie[a * n + b] &= ~t; tie[b * n + a] &= ~t; } relDirty = true; };
const allyOf = a => alliances.find(x => x.members.includes(a));
const sameAlly = (a, b) => { const x = allyOf(a); return !!x && x.members.includes(b); };
const atWar = (a, b) => warT[a * NN() + b] > 0;
const canAttack = (a, b) => b < 0 || (!sameAlly(a, b) && !hasTie(a, b, TIE.MIL));
const hostile = (a, b) => a !== b && a >= 0 && b >= 0 && canAttack(a, b) && (atWar(a, b) || R(a, b) < -40);
const tradeCount = a => { let c = 0; for (let j = 0; j < NN(); j++) if (j !== a && nat[j].alive && hasTie(a, j, TIE.TRADE)) c++; return c; };
let relDirty = true;
function declareWar(a, b) {
  const n = NN(); setTie(a, b, 7, false); addRel(a, b, -45); warT[a * n + b] = warT[b * n + a] = 90; links = links.filter(l => !((l.a === a && l.b === b) || (l.a === b && l.b === a))); netDirty = true;
  const A = allyOf(a), B = allyOf(b);
  if (B) for (const m of B.members) if (m !== b && m !== a) { addRel(m, a, -20); warT[m * n + a] = warT[a * n + m] = 60; setTie(m, a, TIE.MIL, false); }
  if (A) for (const m of A.members) if (m !== a && m !== b) warT[m * n + b] = warT[b * n + m] = 60;
  relDirty = true;
  if (a === me || b === me) { const o = a === me ? b : a; note('⚔️', a === me ? `War with ${nat[o].name}` : `${nat[a].name} declared war!`, a === me ? 'All ties and rail links with them are cut.' : 'They broke all ties and are attacking you.', null, 7, 'bad'); }
}
function leaveAlliance(a) {
  const A = allyOf(a); if (!A) return; A.members = A.members.filter(m => m !== a); for (const m of A.members) addRel(a, m, -10);
  if (A.members.length < 2) { if (A.members.includes(me) && a !== me) note('⭐', `${A.name} dissolved`, 'Your alliance has no other members left.', null, 6); alliances = alliances.filter(x => x !== A); } relDirty = true;
}
function joinAlliance(a, A) { if (A.members.length >= AMX() || A.members.includes(a)) return false; leaveAlliance(a); A.members.push(a); for (const m of A.members) if (m !== a) { setTie(a, m, TIE.DIP | TIE.MIL, true); addRel(a, m, 10); } relDirty = true; return true; }
function newAlliance(founder, other, name) { const used = alliances.map(x => x.name); name = name || PACTS.find(p => !used.includes(p)) || ('League ' + (alliances.length + 1)); const A = { name, members: [] }; alliances.push(A); joinAlliance(founder, A); if (other != null) joinAlliance(other, A); return A; }
function accepts(t, a, kind) {
  const T = nat[t], A = nat[a]; let s = R(a, t) + T.pers * .5 + (A.troops > T.troops * 1.5 ? 8 : 0) - (atWar(t, a) ? 40 : 0);
  if (kind === 'dip') return s > -30;
  if (kind === 'trade') return hasTie(a, t, TIE.DIP) && s > 0;
  if (kind === 'link') return hasTie(a, t, TIE.TRADE) && s > 18 && countB(t, 'city') > 0 && countB(a, 'city') > 0;
  if (kind === 'mil') return hasTie(a, t, TIE.DIP) && s > 25;
  if (kind === 'ally') { const X = allyOf(a); if (X && X.members.length >= AMX()) return false; if (allyOf(t) && allyOf(t) !== X) return s > 75; if (X) { const avg = X.members.reduce((q, m) => q + R(m, t), 0) / X.members.length; s = Math.min(s, avg + 10); } return hasTie(a, t, TIE.MIL) && s > 40; }
  return false;
}
const hasLink = (a, b) => links.some(l => (l.a === a && l.b === b) || (l.a === b && l.b === a));
function addLink(a, b) { if (hasLink(a, b)) return; links.push({ a, b }); netDirty = true; }

// ---------------- buildings ----------------
const POP_T = [0, 400, 1000, 2000, 3500, 5500, 8000, 11000, 15000, 20000], POP_CAP = 28000;
const cityLvl = p => { let l = 0; for (const t of POP_T) if (p >= t) l++; return clamp(l, 1, 10); };
const countB = (o, type) => { let c = 0; for (const b of bld) if (!b.dead && b.owner === o && b.type === type) c++; return c; };
const COST = {
  city: o => Math.round(220 * Math.pow(1.5, Math.max(0, countB(o, 'city') - 1))), fact: o => Math.round(260 * Math.pow(1.45, countB(o, 'fact'))),
  base: o => Math.round(450 * Math.pow(1.6, countB(o, 'base'))), port: o => Math.round(380 * Math.pow(1.55, countB(o, 'port'))),
  factUp: l => Math.round(180 * Math.pow(1.5, l)), baseUp: l => Math.round(300 * Math.pow(1.5, l)), portUp: l => Math.round(260 * Math.pow(1.5, l)),
  tank: l => Math.round(220 * Math.pow(1.45, l)), msl: l => Math.round(320 * Math.pow(1.45, l)), amd: l => Math.round(280 * Math.pow(1.45, l)),
  house: b => Math.round(80 + b.lvl * 70), strike: b => 90 + b.msl * 20, ship: o => Math.round(320 * Math.pow(1.35, ships.filter(s => s.owner === o && s.kind === 'war' && !s.dead).length)), shipUp: l => Math.round(200 * Math.pow(1.5, l)),
};
const maxHP = b => ({ city: 300 + b.lvl * 150, fact: 200 + b.lvl * 110, port: 220 + b.lvl * 110, base: 400 + b.lvl * 220 })[b.type];
const levelUp = (b, k = 'lvl') => { const m0 = maxHP(b); b[k]++; b.hp += maxHP(b) - m0; };
const factInc = l => .9 * Math.pow(l, 1.2), cityTroop = l => .6 * Math.pow(l, 1.35), portInc = l => .55 * l;
const baseR = b => 6 + b.lvl * 1.4, baseDef = b => 1.25 + b.lvl * .1, amdR = b => 8 + b.amd * 2.5, amdP = b => Math.min(.95, .35 + b.amd * .06);
const mslR = b => 22 + b.msl * 5, mslBlast = b => 2 + b.msl * .35, mslCD = b => 30 - b.msl * 1.6;
const shipHP = l => 120 * Math.pow(l, 1.25), shipAtk = l => 10 * l, shipRange = l => 6 + l * .6;
function portWater(i) { const x = i % W; for (const j of [i - W, i + W, x > 0 ? i - 1 : -1, x < W - 1 ? i + 1 : -1]) if (j >= 0 && j < N && owner[j] === -2 && wsize[wcomp[j]] > 150) return j; return -1; }
function canPlace(o, i, type) {
  if (i < 0 || owner[i] !== o) return false; if (type === 'port' && portWater(i) < 0) return false; const x = tx(i), y = ty(i);
  for (let dy = -3; dy <= 3; dy++) for (let dx = -3; dx <= 3; dx++) { const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; if (bAt[Y * W + X] >= 0) return false; }
  return true;
}
function place(o, type, i, free) {
  const n = nat[o], c = free ? 0 : COST[type](o); if (n.money < c || !canPlace(o, i, type)) return null;
  n.money -= c; const b = { id: bld.length, type, owner: o, tile: i, lvl: 1, pop: type === 'city' ? 300 : 0, tank: 0, msl: 0, amd: 0, cd: 0, capital: !!free && type === 'city', water: type === 'port' ? portWater(i) : -1, cityB: [] }; b.hp = maxHP(b);
  bld.push(b); bAt[i] = b.id; if (type === 'base') recomputeProt(); makeMesh(b); netDirty = true; return b;
}
function destroyB(b) { b.dead = true; bAt[b.tile] = -1; removeMesh(b); clearCity(b); if (b.type === 'base') recomputeProt(); if (sel && sel.b === b) closeSide(); netDirty = true; }
function recomputeProt() {
  defMul.fill(1); protOwner.fill(-9);
  for (const b of bld) { if (b.dead || b.type !== 'base') continue; const r = baseR(b), x0 = tx(b.tile), y0 = ty(b.tile), m = baseDef(b);
    for (let dy = -Math.ceil(r); dy <= r; dy++) for (let dx = -Math.ceil(r); dx <= r; dx++) { if (dx * dx + dy * dy > r * r) continue; const X = x0 + dx, Y = y0 + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const i = Y * W + X; if (protOwner[i] === b.owner) defMul[i] = Math.max(defMul[i], m); else { protOwner[i] = b.owner; defMul[i] = m; } } }
}
function captureB(b, o) {
  if (b.type === 'base') { destroyB(b); return; }
  b.owner = o; b.hp = maxHP(b) * .4; if (b.type === 'fact' || b.type === 'port') b.lvl = Math.max(1, b.lvl - 1); else { b.pop *= .6; b.lvl = cityLvl(b.pop); b.capital = false; syncCity(b, true); }
  makeMesh(b); netDirty = true;
}

// ---------------- economy (aggregated once per tick) ----------------
let AG = [];
function aggregate() {
  AG = nat.map(n => ({ cityT: 0, cityM: 0, maxB: 0, fact: 0, port: 0, pop: n.wt * 3, popInc: 0, tank: 0, trade: 0, net: 0, links: 0 }));
  for (const b of bld) { if (b.dead) continue; const a = AG[b.owner];
    if (b.type === 'city') { a.cityT += cityTroop(b.lvl); a.cityM += .25 * b.lvl; a.maxB += 250 * b.lvl; a.pop += b.pop; a.popInc += cityGrow(b); }
    else if (b.type === 'fact') a.fact += factInc(b.lvl); else if (b.type === 'port') a.port += portInc(b.lvl); else a.tank += b.tank; }
  for (const e of netEdges) if (AG[e.o]) AG[e.o].net++;
  for (const l of links) { if (AG[l.a]) AG[l.a].links++; if (AG[l.b]) AG[l.b].links++; }
  for (const n of nat) if (n.alive) AG[n.id].trade = tradeCount(n.id);
}
function stats(n) {
  const a = AG[n.id] || { cityT: 0, cityM: 0, maxB: 0, fact: 0, port: 0, pop: 0, popInc: 0, trade: 0, net: 0, links: 0 };
  const maxT = n.wt * 12 + 150 + a.maxB, k = Math.max(0, 1 - n.troops / maxT), mul = n.me ? 1 : DIFF[cfg.diff].inc;
  const troopInc = (n.wt * .08 + n.troops * .01 + a.cityT) * k * mul;
  const netB = 1 + Math.min(.4, a.net * .04);
  const moneyInc = (n.wt * .01 + a.cityM + a.fact * (1 + .15 * a.trade) + a.port * (1 + .1 * a.trade) + a.trade * .4 + a.links * 1) * netB * (n.me ? 1 : DIFF[cfg.diff].eco);
  return { maxT, troopInc, moneyInc, pop: a.pop, popInc: a.popInc, trade: a.trade, net: a.net, links: a.links, netB };
}
const cityGrow = b => (6 + b.pop * .01) * Math.max(0, 1 - b.pop / POP_CAP);
const atkMul = o => 1 + Math.min(1, ((AG[o] && AG[o].tank) || 0) * .03);

// ---------------- textures: terrain colour, ownership, heat, overlay ----------------
let terrTex, ownTex, heatTex, ovTex, coastTex, ownData, heatData, ovData, ownDirty = true, heatDirty = true, ovDirty = true;
function terrainColour(i) {
  const x = i % W, y = (i / W) | 0, lat = latOf(y), al = Math.abs(lat), h = tileH[i];
  if (owner[i] === -2) return [22, 54, 82];
  const m = moist(x, y);
  let c;
  if (al > 72) c = [214, 222, 222]; else if (al > 62) c = [168, 178, 160];
  else if (al > 14 && al < 34 && m < .5) c = [214, 190, 140]; else if (al > 34 && al < 50 && m < .38) c = [196, 184, 140];
  else if (al < 14) c = [92, 136, 92]; else c = [140, 160, 108];
  if (terr[i]) c = mix3(c, [138, 128, 112], .6); if (h > 5) c = mix3(c, [236, 238, 234], clamp((h - 5) / 1.2, 0, .85));
  const g = (moist(x * 3.1, y * 3.1) - .5) * 18; return [c[0] + g, c[1] + g, c[2] + g * .7];
}
let moist = () => .5; const mix3 = (a, b, t) => [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t, a[2] + (b[2] - a[2]) * t];
function buildTextures() {
  const m1 = noise2(); moist = (x, y) => m1(x * .025, y * .025);
  const td = new Uint8Array(N * 4), cd = new Uint8Array(N * 4);
  for (let i = 0; i < N; i++) { const x = i % W, y = (i / W) | 0, p = ((H - 1 - y) * W + x) * 4, c = terrainColour(i); td[p] = clamp(c[0], 0, 255); td[p + 1] = clamp(c[1], 0, 255); td[p + 2] = clamp(c[2], 0, 255); td[p + 3] = 255;
    const s = owner[i] === -2 ? clamp(1 - distC[i] / 9, 0, 1) : 1; cd[p] = s * 255; cd[p + 3] = 255; }
  { const tmp = new Float32Array(N); for (let i = 0; i < N; i++) tmp[i] = cd[pix(i)]; for (let pass = 0; pass < 2; pass++) { const o = new Float32Array(N); for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) { let s = 0, c = 0; for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) { const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; s += tmp[Y * W + X]; c++; } o[y * W + x] = s / c; } tmp.set(o); } for (let i = 0; i < N; i++) cd[pix(i)] = tmp[i]; }
  const mk = (d, nearest) => { const t = new THREE.DataTexture(d, W, H, THREE.RGBAFormat); t.magFilter = nearest ? THREE.NearestFilter : THREE.LinearFilter; t.minFilter = nearest ? THREE.NearestFilter : THREE.LinearFilter; t.generateMipmaps = false; t.needsUpdate = true; return t; };
  [terrTex, ownTex, heatTex, ovTex, coastTex].forEach(t => t && t.dispose());
  terrTex = mk(td, false); terrTex.colorSpace = THREE.SRGBColorSpace; coastTex = mk(cd, false);
  ownData = new Uint8Array(N * 4); ownTex = mk(ownData, true); ownTex.colorSpace = THREE.SRGBColorSpace;
  heatData = new Uint8Array(N * 4); heatTex = mk(heatData, false); ovData = new Uint8Array(N * 4); ovTex = mk(ovData, true); ovTex.colorSpace = THREE.SRGBColorSpace;
}
const pix = i => ((H - 1 - ty(i)) * W + tx(i)) * 4;
function relCode(o) { if (o === me) return 255; if (me < 0) return 128; if (sameAlly(me, o) || hasTie(me, o, TIE.MIL)) return 96; if (atWar(me, o)) return 200; return 150; }
function paintOwn(i) { const o = owner[i], p = pix(i); if (o < 0) { ownData[p + 3] = 0; ownData[p] = ownData[p + 1] = ownData[p + 2] = 0; } else { const c = nat[o].col; ownData[p] = c[0]; ownData[p + 1] = c[1]; ownData[p + 2] = c[2]; ownData[p + 3] = relCode(o); } ownDirty = true; }
function paintAllOwn() { for (let i = 0; i < N; i++) paintOwn(i); }
// heat (R = combat glow, G = trench scars)
let heatList = [], heatSet = new Uint8Array(0);
function heat(i, war) { const p = pix(i); heatData[p] = 255; if (war) heatData[p + 1] = Math.max(heatData[p + 1], 190); if (!heatSet[i]) { heatSet[i] = 1; heatList.push(i); } heatDirty = true; }
function decayHeat(dt) {
  if (!heatList.length) return; const dr = 255 * dt / 2.2, dg = 255 * dt / 25; const keep = [];
  for (const i of heatList) { const p = pix(i); heatData[p] = Math.max(0, heatData[p] - dr); heatData[p + 1] = Math.max(0, heatData[p + 1] - dg); if (heatData[p] > 0 || heatData[p + 1] > 0) keep.push(i); else heatSet[i] = 0; }
  heatList = keep; heatDirty = true;
}
let ovList = [];
function setOverlay(list) { for (const i of ovList) { const p = pix(i); ovData[p + 3] = 0; } ovList = []; for (const [i, c, a] of list) { const p = pix(i); ovData[p] = c[0]; ovData[p + 1] = c[1]; ovData[p + 2] = c[2]; ovData[p + 3] = a; ovList.push(i); } ovDirty = true; }
function circleTiles(c, r, col, out, a = 60) {
  const x0 = tx(c), y0 = ty(c);
  for (let dy = -Math.ceil(r); dy <= r; dy++) for (let dx = -Math.ceil(r); dx <= r; dx++) { const d2 = dx * dx + dy * dy; if (d2 > r * r) continue; const X = x0 + dx, Y = y0 + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const i = Y * W + X; out.push([i, col, d2 > (r - 1.1) * (r - 1.1) ? 200 : a]); }
}
function refreshOverlay() {
  const L = [];
  if (sel && sel.b && !sel.b.dead && sel.b.type === 'base') { const b = sel.b; circleTiles(b.tile, baseR(b), PAL.teal, L); if (b.amd) circleTiles(b.tile, amdR(b), PAL.ivory, L, 30); if (b.msl && b.owner === me) circleTiles(b.tile, mslR(b), PAL.coral, L, 30); }
  if (mode === 'missile') for (const b of bld) if (!b.dead && b.owner === me && b.type === 'base' && b.msl) circleTiles(b.tile, mslR(b), PAL.coral, L, 34);
  if (hoverTile >= 0 && ['city', 'fact', 'base', 'port'].includes(mode)) { const ok = canPlace(me, hoverTile, mode); if (mode === 'base' && ok) circleTiles(hoverTile, 7.4, PAL.teal, L); circleTiles(hoverTile, 1.9, ok ? PAL.gold : PAL.coral, L, 190); }
  if (hoverTile >= 0 && mode === 'missile') { const src = missileSource(hoverTile); if (src) circleTiles(hoverTile, mslBlast(src), PAL.coral, L, 210); }
  setOverlay(L);
}

// ---------------- attacks (smooth fronts) ----------------
function setOwner(i, o, war) {
  const p = owner[i]; if (p >= 0) { nat[p].tiles--; nat[p].wt -= wgt[i]; } owner[i] = o; if (o >= 0) { nat[o].tiles++; nat[o].wt += wgt[i]; } paintOwn(i); heat(i, war);
  const bi = bAt[i]; if (bi >= 0 && o >= 0) captureB(bld[bi], o);
  frontEv.push(i); if (frontEv.length > 3000) frontEv.splice(0, 1000);
}
function launch(a, t, amount) {
  const A = nat[a]; amount = Math.min(amount, A.troops); if (amount < 1 || !A.alive) return false;
  if (t >= 0 && (time < cease || !canAttack(a, t))) return false;
  if (t >= 0) {
    if (hasTie(a, t, TIE.DIP | TIE.TRADE) || !atWar(a, t)) declareWar(a, t);
    warT[a * NN() + t] = warT[t * NN() + a] = Math.max(warT[a * NN() + t], 60);
    const rv = atk.find(x => x.a === t && x.t === a && !x.dead); if (rv) { const m = Math.min(rv.b, amount); rv.b -= m; amount -= m; A.troops -= m; if (rv.b <= 0) endAtk(rv, false); if (amount < 1) return true; }
    callToArms(t, a);
  }
  A.troops -= amount; const ex = atk.find(x => x.a === a && x.t === t && !x.dead); if (ex) ex.b += amount; else atk.push({ a, t, b: amount, c: [], p2: [], p3: [], fr: [] }); if (a === me) attacked = true; return true;
}
function endAtk(x, refund = true) { if (refund && nat[x.a].alive) nat[x.a].troops += x.b; x.b = 0; x.dead = true; }
function callToArms(victim, aggressor) {
  const helpers = new Set(); const A = allyOf(victim); if (A) A.members.forEach(m => helpers.add(m)); for (let j = 0; j < NN(); j++) if (hasTie(victim, j, TIE.MIL)) helpers.add(j);
  helpers.delete(victim); helpers.delete(aggressor);
  for (const h of helpers) {
    const Hn = nat[h]; if (!Hn.alive || Hn.me || !canAttack(h, aggressor) || time < cease || !(adj[h] && adj[h][aggressor]) || atk.some(x => x.a === h && x.t === aggressor && !x.dead)) continue;
    if (Hn.troops < stats(Hn).maxT * .25) continue;
    warT[h * NN() + aggressor] = warT[aggressor * NN() + h] = 60; setTie(h, aggressor, 7, false); addRel(h, aggressor, -15);
    atk.push({ a: h, t: aggressor, b: Hn.troops * .35, c: [], p2: [], p3: [], fr: [] }); Hn.troops *= .65;
    if (victim === me) note('🤝', `${Hn.name} joins the fight`, `Your ally attacks ${nat[aggressor].name}.`, null, 6, 'good');
  }
}
function kill(T, A) {
  T.alive = false; T.troops = 0; atk.forEach(x => { if (x.a === T.id || x.t === T.id) endAtk(x, x.a !== T.id); }); leaveAlliance(T.id); A.kills++;
  for (const s of ships) if (s.owner === T.id) killShip(s);
  links = links.filter(l => l.a !== T.id && l.b !== T.id); netDirty = true;
  if (T.me) over(false, `${A.name} took your last province.`); else if (A.me || cent[T.id]) note('💀', `${T.name} has fallen`, `Conquered by ${A.name}.`, null, 5, A.me ? 'good' : '');
}
function stepAttacks(dt) {
  atk = atk.filter(x => !x.dead); if (!atk.length) return;
  const map = new Map(); for (const x of atk) { x.c.length = 0; x.p2.length = 0; x.p3.length = 0; x.last = -1; map.set(x.a * 1024 + (x.t + 1), x); }
  for (let i = 0; i < N; i++) {
    const o = owner[i]; if (o === -2) continue; const x = i % W;
    const up = i >= W ? owner[i - W] : -2, dn = i < N - W ? owner[i + W] : -2, lf = x > 0 ? owner[i - 1] : -2, rt = x < W - 1 ? owner[i + 1] : -2;
    for (const oj of [up, dn, lf, rt]) { if (oj < 0 || oj === o) continue; const A = map.get(oj * 1024 + (o + 1)); if (!A || A.last === i) continue; A.last = i; const k = (up === oj) + (dn === oj) + (lf === oj) + (rt === oj); (k >= 3 ? A.p3 : k === 2 ? A.p2 : A.c).push(i); }
  }
  for (const x of atk) {
    if (x.dead) continue; const A = nat[x.a], T = x.t >= 0 ? nat[x.t] : null, total = x.c.length + x.p2.length + x.p3.length;
    if (!A.alive || (T && !T.alive) || !total) { endAtk(x); continue; }
    const k = Math.max(1, Math.ceil(total * .16 * dt * 10)), am = atkMul(x.a), war = !!T;
    // order: fill pockets first (smooth fronts), then 2-neighbour tiles, then random frontier
    const c = x.c; for (let j = c.length - 1; j > 0; j--) { const r = (rnd() * (j + 1)) | 0; const t = c[j]; c[j] = c[r]; c[r] = t; }
    const order = x.p3.concat(x.p2, c); x.fr = order.length > 80 ? order.slice(0, 80) : order;
    let done = 0;
    for (const i of order) {
      if (done >= k && !(x.p3.includes && done < x.p3.length)) break;
      if (owner[i] !== x.t) continue; const tm = terr[i] ? 1.7 : 1;
      let cost; if (!T) cost = 1.1 * tm / am; else { const dens = T.troops / Math.max(1, T.tiles), dm = protOwner[i] === T.id ? defMul[i] : 1; cost = (1.6 + dens * 1.15) * tm * dm / am; }
      if (x.b < cost) { endAtk(x); break; }
      x.b -= cost; if (T) { const dens = T.troops / Math.max(1, T.tiles); T.troops = Math.max(0, T.troops - dens * .85); }
      setOwner(i, x.a, war); done++; if (T && T.tiles <= 0) { kill(T, A); break; }
    }
    if (x.b < 1) endAtk(x);
  }
}

// ---------------- missiles ----------------
function missileSource(target) { let best = null, bd = 1e9; for (const b of bld) { if (b.dead || b.owner !== me || b.type !== 'base' || !b.msl || b.cd > 0) continue; const d = dist(b.tile, target); if (d <= mslR(b) && d < bd) { bd = d; best = b; } } return best; }
function fireMissile(src, target) {
  const o = src.owner, n = nat[o], T = owner[target]; if (T < 0 || T === o || time < cease || !canAttack(o, T)) return false;
  const c = COST.strike(src); if (n.money < c || src.cd > 0) return false; if (!atWar(o, T)) declareWar(o, T); n.money -= c; src.cd = mslCD(src);
  let icp = null; const defs = new Set([T]); const A = allyOf(T); if (A) A.members.forEach(m => defs.add(m));
  for (const b of bld) { if (b.dead || b.type !== 'base' || !b.amd || !defs.has(b.owner)) continue; if (dist(b.tile, target) <= amdR(b) && rnd() < amdP(b)) { icp = b; break; } }
  const m = { src, from: src.tile, to: target, t: 0, dur: 2.2 + dist(src.tile, target) / 30, owner: o, target: T, lvl: src.msl, icp, done: false }; missiles.push(m); fxMissile(m); return true;
}
function impact(m) {
  const T = nat[m.target], r = 2 + m.lvl * .35; if (!T || !T.alive) return; let hit = 0; const x0 = tx(m.to), y0 = ty(m.to);
  for (let dy = -Math.ceil(r); dy <= r; dy++) for (let dx = -Math.ceil(r); dx <= r; dx++) { if (dx * dx + dy * dy > r * r) continue; const X = x0 + dx, Y = y0 + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const i = Y * W + X; if (owner[i] === T.id) { hit++; heat(i, true); } const bi = bAt[i]; if (bi >= 0) damageB(bld[bi], m); }
  const dens = T.troops / Math.max(1, T.tiles), loss = 25 + m.lvl * 60 + hit * dens * .6; T.troops = Math.max(0, T.troops - loss);
  if (m.target === me) note('💥', 'Missile strike!', `${nat[m.owner].name} hit you: −${fmt(loss)} troops.`, null, 5, 'bad'); if (m.owner === me) note('🎯', 'Strike confirmed', `${T.name} lost ${fmt(loss)} troops.`, null, 4, 'good');
}
function damageB(b, m) {
  if (b.dead || b.owner === m.owner) return; b.hp -= 140 + m.lvl * 70; if (b.type === 'city') { b.pop *= .93; syncCity(b, true); }
  if (b.hp > 0) return; b.hp = maxHP(b) * .5;
  if (b.type === 'city') { b.pop *= .7; b.lvl = cityLvl(b.pop); syncCity(b, true); } else if (b.type === 'fact' || b.type === 'port') b.lvl = Math.max(1, b.lvl - 1);
  else { if (b.tank) b.tank--; else if (b.msl) b.msl--; else if (b.amd) b.amd--; else if (b.lvl > 1) b.lvl--; else return destroyB(b); recomputeProt(); }
  makeMesh(b);
}

// ---------------- naval: paths, fleets, invasions ----------------
const NB8 = [[1, 0], [-1, 0], [0, 1], [0, -1], [1, 1], [1, -1], [-1, 1], [-1, -1]];
let bfsPrev = null, bfsMark = null, bfsStamp = 1;
function waterPath(from, goalSet, maxNodes = 160000) {
  if (!bfsPrev || bfsPrev.length !== N) { bfsPrev = new Int32Array(N); bfsMark = new Int32Array(N); }
  bfsStamp++; const q = []; q.push(from); bfsMark[from] = bfsStamp; bfsPrev[from] = -1; let h = 0, goal = -1;
  while (h < q.length && h < maxNodes) { const k = q[h++]; if (goalSet.has(k)) { goal = k; break; } const x = k % W, y = (k / W) | 0;
    for (const [dx, dy] of NB8) { const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const j = Y * W + X; if (owner[j] !== -2 || bfsMark[j] === bfsStamp) continue; bfsMark[j] = bfsStamp; bfsPrev[j] = k; q.push(j); } }
  if (goal < 0) return null; const p = []; for (let k = goal; k >= 0; k = bfsPrev[k]) p.push(k); p.reverse();
  // smooth: keep only turning points with clear water line of sight
  const out = [p[0]]; let a = 0; for (let k = 2; k < p.length; k++) if (!clearWater(p[a], p[k])) { out.push(p[k - 1]); a = k - 1; } out.push(p[p.length - 1]);
  return out.map(i => ({ x: tx(i) + .5, y: ty(i) + .5 }));
}
function clearWater(a, b) { const x0 = tx(a), y0 = ty(a), x1 = tx(b), y1 = ty(b), n = Math.max(Math.abs(x1 - x0), Math.abs(y1 - y0)); for (let k = 1; k < n; k++) { const X = Math.round(x0 + (x1 - x0) * k / n), Y = Math.round(y0 + (y1 - y0) * k / n); if (owner[Y * W + X] !== -2) return false; } return true; }
function coastGoals(L) { const s = new Set(), x = tx(L), y = ty(L); for (const [dx, dy] of NB8) { const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const j = Y * W + X; if (owner[j] === -2) s.add(j); } return s; }
function nearestCoastTile(i, r = 6) { if (coastGoals(i).size) return i; let best = -1, bd = 1e9; const x0 = tx(i), y0 = ty(i); for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) { const X = x0 + dx, Y = y0 + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const j = Y * W + X; if (owner[j] !== owner[i] || !coastGoals(j).size) continue; const d = dx * dx + dy * dy; if (d < bd) { bd = d; best = j; } } return best; }
let shipId = 0;
function spawnShip(o, port, kind, troops = 0, dest = -1, path = null) {
  const s = { id: shipId++, owner: o, kind, lvl: kind === 'war' ? 1 : 0, hp: kind === 'war' ? shipHP(1) : troops, troops, x: tx(port.water) + .5, y: ty(port.water) + .5, path: path || [], port, dest, target: dest >= 0 ? owner[dest] : -1, cd: 0, dead: false, heading: 0, idle: 0 };
  ships.push(s); makeShipMesh(s); return s;
}
function invade(o, L, amount) {
  const n = nat[o], T = owner[L]; if (L < 0 || T === o || T === -2 || amount < 5) return 'bad';
  if (T >= 0 && (time < cease || !canAttack(o, T))) return 'blocked';
  const goals = coastGoals(L); if (!goals.size) return 'inland';
  let best = null; for (const b of bld) { if (b.dead || b.owner !== o || b.type !== 'port') continue; const wc = wcomp[b.water]; let ok = false; for (const g of goals) if (wcomp[g] === wc) ok = true; if (!ok) continue; const d = dist(b.tile, L); if (!best || d < best.d) best = { b, d }; }
  if (!best) return 'noport';
  const path = waterPath(best.b.water, goals); if (!path) return 'nopath';
  if (T >= 0 && !atWar(o, T)) declareWar(o, T);
  amount = Math.min(amount, n.troops); n.troops -= amount; spawnShip(o, best.b, 'trans', amount, L, path); if (o === me) attacked = true; return 'ok';
}
function killShip(s) { s.dead = true; removeShipMesh(s); if (sel && sel.s === s) closeSide(); }
function landTransport(s) {
  const L = s.dest, T = owner[L], n = nat[s.owner]; killShip(s); if (!n.alive) return;
  if (T === s.owner) { n.troops += s.troops; return; }
  if (T >= 0 && !canAttack(s.owner, T)) { n.troops += s.troops; return; }
  const tn = T >= 0 ? nat[T] : null, dens = tn ? tn.troops / Math.max(1, tn.tiles) : 0, cost = tn ? (2 + dens * 1.6) * (protOwner[L] === T ? defMul[L] : 1) : 1.2;
  if (s.troops < cost * 3) { if (s.owner === me) note('🌊', 'Landing failed', 'The defenders were too strong.', null, 4, 'bad'); return; }
  s.troops -= cost; if (tn) tn.troops = Math.max(0, tn.troops - dens); setOwner(L, s.owner, !!tn); if (tn && tn.tiles <= 0) kill(tn, n);
  atk.push({ a: s.owner, t: T, b: s.troops, c: [], p2: [], p3: [], fr: [] });
  if (s.owner === me) note('⚓', 'Beachhead secured', `Your troops landed in ${tn ? tn.name : 'new land'}.`, null, 4, 'good'); else if (T === me) note('🌊', 'Enemy landing!', `${n.name} landed troops on your coast.`, null, 5, 'bad');
}
function stepShips(dt) {
  for (const s of ships) {
    if (s.dead) continue; const sp = (s.kind === 'war' ? 7 + s.lvl * .25 : 11) * dt;
    if (s.path.length) { const p = s.path[0], dx = p.x - s.x, dy = p.y - s.y, d = Math.hypot(dx, dy); if (d <= sp) { s.x = p.x; s.y = p.y; s.path.shift(); } else { s.x += dx / d * sp; s.y += dy / d * sp; s.heading = Math.atan2(dy, dx); } }
    else if (s.kind === 'trans') { landTransport(s); continue; }
    if (s.kind !== 'war') continue; s.cd -= dt; if (s.cd > 0) continue;
    let best = null, bd = shipRange(s.lvl);
    for (const t of ships) { if (t.dead || t === s || !hostile(s.owner, t.owner)) continue; const d = Math.hypot(t.x - s.x, t.y - s.y); if (d < bd) { bd = d; best = t; } }
    if (best) { s.cd = 1.1; const dmg = shipAtk(s.lvl) * (.8 + rnd() * .4); fxShot(s, best);
      if (best.kind === 'trans') { best.troops -= dmg * 3; if (best.troops <= 0) { killShip(best); if (best.owner === me) note('🌊', 'Transport sunk', `${nat[s.owner].name}'s warship destroyed your troops at sea.`, null, 4, 'bad'); else if (s.owner === me) note('⚓', 'Transport sunk', `You destroyed ${nat[best.owner].name}'s invasion.`, null, 4, 'good'); } }
      else { best.hp -= dmg; if (best.hp <= 0) { killShip(best); fxBoom(best.x, best.y, 0.4, 2.4); if (best.owner === me) note('⚓', 'Warship lost', '', null, 3, 'bad'); else if (s.owner === me) note('⚓', 'Enemy warship sunk', `${nat[best.owner].name} lost a ship.`, null, 3, 'good'); } } }
    else s.cd = .4;
  }
  ships = ships.filter(s => !s.dead);
}
function orderShip(s, i) { const st = clamp(Math.floor(s.y), 0, H - 1) * W + clamp(Math.floor(s.x), 0, W - 1); if (owner[i] !== -2 || owner[st] !== -2 || wcomp[i] !== wcomp[st]) return false; const p = waterPath(st, new Set([i])); if (!p) return false; s.path = p.slice(1); return true; }
function thinkNavy(B) {
  const ports = bld.filter(b => !b.dead && b.owner === B.id && b.type === 'port'); if (!ports.length) return;
  const myShips = ships.filter(s => s.owner === B.id && s.kind === 'war');
  const cap = ports.reduce((q, p) => q + p.lvl, 0);
  if (myShips.length < Math.min(cap, 1 + (B.tiles / 800 | 0)) && B.money > COST.ship(B.id) * 1.3 && time > cease) { B.money -= COST.ship(B.id); spawnShip(B.id, ports[(rnd() * ports.length) | 0], 'war'); }
  for (const s of myShips) { if (s.lvl < s.port.lvl && B.money > COST.shipUp(s.lvl) * 2) { B.money -= COST.shipUp(s.lvl); s.lvl++; s.hp = shipHP(s.lvl); makeShipMesh(s); }
    if (s.path.length) continue; let tgt = null, bd = 40; for (const t of ships) { if (t.dead || !hostile(B.id, t.owner)) continue; const d = Math.hypot(t.x - s.x, t.y - s.y); if (d < bd) { bd = d; tgt = t; } }
    if (tgt) orderShip(s, ty(Math.floor(tgt.y)) * W + Math.floor(tgt.x)); else if (rnd() < .3) { const p = s.port; const a = rnd() * 6.28, r = 6 + rnd() * 14, X = clamp(Math.round(tx(p.water) + Math.cos(a) * r), 0, W - 1), Y = clamp(Math.round(ty(p.water) + Math.sin(a) * r), 0, H - 1); orderShip(s, Y * W + X); } }
  // invasions when no land targets
  if (time < cease || ships.some(s => s.owner === B.id && s.kind === 'trans')) return;
  const st = stats(B); if (B.troops < st.maxT * .5) return;
  const nb = adj[B.id] || {}; const landT = Object.keys(nb).some(k => +k >= 0 && canAttack(B.id, +k) && (atWar(B.id, +k) || R(B.id, +k) < 0));
  if (landT && rnd() > .15) return;
  let best = null, bs = -1e9;
  for (const T of nat) { if (!T.alive || T.id === B.id || !canAttack(B.id, T.id) || R(B.id, T.id) > 10) continue; if (T.me && time < 240 && !atWar(B.id, T.id)) continue; if (!T.coast.length) continue; const L = T.coast[(rnd() * T.coast.length) | 0]; const d = dist(ports[0].tile, L); if (d > 140) continue; const s = -d * .05 - T.troops / (B.troops + 1) * 4 + (atWar(B.id, T.id) ? 4 : 0) + (T.me ? DIFF[cfg.diff].agg : 0); if (s > bs) { bs = s; best = L; } }
  if (best != null) invade(B.id, best, B.troops * .35);
}

// ---------------- infrastructure network (roads & rail) ----------------
let netDirty = true;
function rebuildNet() {
  netEdges = []; const by = new Map(); for (const b of bld) { if (b.dead) continue; if (!by.has(b.owner)) by.set(b.owner, []); by.get(b.owner).push(b); }
  const imp = b => (b.type === 'city' && b.lvl >= 3) || (b.type === 'fact' && b.lvl >= 3) || b.type === 'port';
  for (const [o, list] of by) {
    if (list.length < 2) continue; const inT = new Set([0]); const bestD = list.map((b, k) => k === 0 ? 0 : dist(list[0].tile, b.tile)), from = list.map(() => 0);
    while (inT.size < list.length) { let k = -1, kd = 1e9; for (let j = 0; j < list.length; j++) if (!inT.has(j) && bestD[j] < kd) { kd = bestD[j]; k = j; } if (k < 0 || kd > 90) break; inT.add(k);
      const A = list[from[k]], B = list[k]; if (lineOk(A.tile, B.tile, o)) netEdges.push({ o, a: A.tile, b: B.tile, rail: imp(A) && imp(B) });
      for (let j = 0; j < list.length; j++) if (!inT.has(j)) { const d = dist(B.tile, list[j].tile); if (d < bestD[j]) { bestD[j] = d; from[j] = k; } } }
  }
  for (const l of links) { const ca = bld.filter(b => !b.dead && b.owner === l.a && b.type === 'city'), cb = bld.filter(b => !b.dead && b.owner === l.b && b.type === 'city'); let best = null; for (const x of ca) for (const y of cb) { const d = dist(x.tile, y.tile); if (!best || d < best.d) best = { x, y, d }; } if (best && best.d < 160) netEdges.push({ o: -1, a: best.x.tile, b: best.y.tile, rail: true, link: true, la: l.a, lb: l.b }); }
  buildNetMesh(); netDirty = false;
}
function lineOk(a, b, o) { const x0 = tx(a), y0 = ty(a), x1 = tx(b), y1 = ty(b), n = Math.max(1, Math.max(Math.abs(x1 - x0), Math.abs(y1 - y0))); let wtr = 0, fr = 0; for (let k = 0; k <= n; k++) { const i = Math.round(y0 + (y1 - y0) * k / n) * W + Math.round(x0 + (x1 - x0) * k / n); if (owner[i] === -2) wtr++; else if (owner[i] !== o) fr++; } return wtr / n < .12 && fr / n < .35; }

// ---------------- AI ----------------
function thinkWar(B) {
  const st = stats(B), m = st.maxT, ag = DIFF[cfg.diff].agg, nb = adj[B.id] || {}, ready = B.troops / m;
  if (nb[-1] && B.troops > 30 && ready > .12) { launch(B.id, -1, B.troops * (.35 + rnd() * .3)); return; }
  if (time < cease) return;
  for (const b of bld) {
    if (b.dead || b.owner !== B.id || b.type !== 'base' || !b.msl || b.cd > 0 || B.money < COST.strike(b) * 1.5) continue; let tgt = -1, bs = -1e9;
    for (const c of bld) { if (c.dead || c.owner === B.id || !canAttack(B.id, c.owner) || !(atWar(B.id, c.owner) || R(B.id, c.owner) < -30)) continue; const d = dist(b.tile, c.tile); if (d > mslR(b)) continue; const s = (c.type === 'base' ? 3 : c.type === 'city' ? 2 : 1) * c.lvl - d * .02; if (s > bs) { bs = s; tgt = c.tile; } }
    if (tgt >= 0 && rnd() < .5 * ag + .2) fireMissile(b, tgt);
  }
  if (ready < .6 - ag * .25) return; let best = null, bs = -1e9;
  for (const k in nb) { const t = +k; if (t < 0) continue; const T = nat[t]; if (!T || !T.alive || !canAttack(B.id, t)) continue; if (T.me && time < 150 + cfg.diff * -40 + 40 && !atWar(B.id, t)) continue; const r = R(B.id, t); if (r > 25 && !atWar(B.id, t)) continue; if (hasTie(B.id, t, TIE.DIP) && r > -15 && !atWar(B.id, t)) continue;
    const dens = T.troops / Math.max(1, T.tiles), my = B.troops / Math.max(1, B.tiles); const s = (my - dens) * 2 + nb[k] * .05 - T.troops / (B.troops + 1) * 3 - r * .05 + (atWar(B.id, t) ? 6 : 0) + (T.me ? ag * 1.2 : 0) + rnd() * 2; if (s > bs) { bs = s; best = t; } }
  if (best === null) return; const T = nat[best]; if (B.troops / (T.troops + 1) < .7 - ag * .25 && ready < .92 && !atWar(B.id, best)) return;
  launch(B.id, best, B.troops * (.45 + ag * .3 + rnd() * .15));
}
function pickOwn(B, pred) { const s = B.sample; for (let k = 0; k < 12 && s.length; k++) { const i = s[(rnd() * s.length) | 0]; if (owner[i] === B.id && (!pred || pred(i))) return i; } return -1; }
function thinkEco(B) {
  const o = B.id, cities = countB(o, 'city'), facts = countB(o, 'fact'), bases = countB(o, 'base'), ports = countB(o, 'port');
  const want = []; if (cities < 1 + B.wt / 700) want.push('city'); if (facts < Math.max(1, cities)) want.push('fact');
  if (B.coast.length && ports < 1 + (B.tiles / 2500 | 0)) want.push('port'); if (time > cease && bases < Math.floor(B.tiles / 1600) + (B.tiles > 500 ? 1 : 0)) want.push('base');
  for (const t of want) { if (B.money >= COST[t](o)) { const i = t === 'port' ? (B.coast.length ? B.coast[(rnd() * B.coast.length) | 0] : -1) : pickOwn(B, j => canPlace(o, j, t)); if (i >= 0 && canPlace(o, i, t)) { place(o, t, i); return; } } }
  const mine = bld.filter(b => !b.dead && b.owner === o && b.type !== 'city'); if (!mine.length) return; const b = mine[(rnd() * mine.length) | 0];
  if (b.type === 'fact' && b.lvl < 10 && B.money > COST.factUp(b.lvl) * 1.2) { B.money -= COST.factUp(b.lvl); levelUp(b); makeMesh(b); return; }
  if (b.type === 'port' && b.lvl < 10 && B.money > COST.portUp(b.lvl) * 1.3) { B.money -= COST.portUp(b.lvl); levelUp(b); makeMesh(b); return; }
  if (b.type === 'base') { const opts = []; if (b.lvl < 10) opts.push(['lvl', COST.baseUp(b.lvl)]); if (b.tank < b.lvl) opts.push(['tank', COST.tank(b.tank)]); if (b.msl < b.lvl && cfg.diff > 0) opts.push(['msl', COST.msl(b.msl)]); if (b.amd < b.lvl) opts.push(['amd', COST.amd(b.amd)]);
    const op = opts[(rnd() * opts.length) | 0]; if (op && B.money > op[1] * 1.15) { B.money -= op[1]; levelUp(b, op[0]); recomputeProt(); makeMesh(b); } }
}
function thinkDip(B) {
  const o = B.id, n = NN(), nb = adj[o] || {};
  const cand = Object.keys(nb).map(Number).filter(j => j >= 0); for (let k = 0; k < 3; k++) cand.push((rnd() * n) | 0);
  for (const j of cand) {
    if (j === o || !nat[j] || !nat[j].alive || atWar(o, j)) continue; const r = R(o, j);
    if (nat[j].me) {
      if (time - lastPropose < 35 || document.querySelectorAll('.nt .bt').length || rnd() > .35) continue; let kind = null;
      if (!hasTie(o, j, TIE.DIP) && r > -5) kind = 'dip'; else if (hasTie(o, j, TIE.DIP) && !hasTie(o, j, TIE.TRADE) && r > 15) kind = 'trade';
      else if (hasTie(o, j, TIE.TRADE) && !hasLink(o, j) && r > 28 && countB(o, 'city') && countB(j, 'city')) kind = 'link';
      else if (hasTie(o, j, TIE.TRADE) && !hasTie(o, j, TIE.MIL) && r > 40) kind = 'mil';
      else if (hasTie(o, j, TIE.MIL) && !sameAlly(o, j) && r > 55 && !(allyOf(me) && allyOf(me).members.length >= AMX()) && !(allyOf(o) && allyOf(o).members.length >= AMX())) kind = 'ally';
      if (kind) { lastPropose = time; propose(o, kind); } continue;
    }
    if (!hasTie(o, j, TIE.DIP) && r > -10 && rnd() < .3) { setTie(o, j, TIE.DIP, true); continue; }
    if (hasTie(o, j, TIE.DIP) && !hasTie(o, j, TIE.TRADE) && r > 10 && rnd() < .3) { setTie(o, j, TIE.TRADE, true); continue; }
    if (hasTie(o, j, TIE.TRADE) && !hasLink(o, j) && r > 25 && nb[j] && rnd() < .15) { addLink(o, j); continue; }
    if (hasTie(o, j, TIE.TRADE) && !hasTie(o, j, TIE.MIL) && r > 35 && rnd() < .25) { setTie(o, j, TIE.MIL, true); continue; }
    if (hasTie(o, j, TIE.MIL) && r > 52 && !sameAlly(o, j) && rnd() < .2) { const A = allyOf(o), Bj = allyOf(j);
      if (!A && !Bj) { const X = newAlliance(o, j); if (adj[me] && (adj[me][o] || adj[me][j])) note('⭐', `${X.name} formed`, `${nat[o].name} and ${nat[j].name} became allies.`, null, 5); }
      else if (A && !Bj && A.members.length < AMX() && !A.members.includes(me)) joinAlliance(j, A); else if (!A && Bj && Bj.members.length < AMX() && !Bj.members.includes(me)) joinAlliance(o, Bj); }
    if (r < -25 && hasTie(o, j, TIE.TRADE | TIE.MIL)) setTie(o, j, TIE.TRADE | TIE.MIL, false);
  }
  const A = allyOf(o); if (A) { const avg = A.members.filter(m => m !== o).reduce((q, m) => q + R(o, m), 0) / Math.max(1, A.members.length - 1); if (avg < 5) leaveAlliance(o); }
}
const KIND = { dip: 'diplomatic ties', trade: 'a trade agreement', mil: 'a military pact', ally: 'an alliance', link: 'a rail link' };
function propose(from, kind) { note('📜', `${nat[from].name} proposes ${KIND[kind]}`, `Relations: ${R(from, me) | 0}`, [['Accept', () => acceptOffer(from, kind)], ['Decline', () => addRel(from, me, -4)]], 18); $('#dD').classList.remove('hide'); }
function acceptOffer(from, kind) {
  if (!nat[from].alive) return;
  if (kind === 'dip') setTie(from, me, TIE.DIP, true); else if (kind === 'trade') setTie(from, me, TIE.DIP | TIE.TRADE, true); else if (kind === 'mil') setTie(from, me, TIE.DIP | TIE.MIL, true); else if (kind === 'link') addLink(from, me);
  else if (kind === 'ally') { const A = allyOf(me) || allyOf(from); if (A) { if (A.members.length >= AMX()) return note('⭐', 'Alliance is full', `Max ${AMX()} members.`, null, 4); joinAlliance(A.members.includes(me) ? from : me, A); } else newAlliance(me, from); }
  addRel(from, me, 6); note('✅', 'Agreement signed', `${KIND[kind]} with ${nat[from].name}.`, null, 4, 'good'); paintAllOwn(); refreshPanel();
}
// adjacency, centroids, samples, relations (1/s)
function scan() {
  const n = NN(); adj = nat.map(() => ({})); const sx = new Float64Array(n), sy = new Float64Array(n), ct = new Int32Array(n), seen = new Int32Array(n), cseen = new Int32Array(n);
  for (const N_ of nat) { N_.sample.length = 0; N_.coast.length = 0; }
  for (let i = 0; i < N; i++) {
    const o = owner[i]; if (o === -2) continue; const x = i % W, y = (i / W) | 0;
    if (o >= 0) { sx[o] += x; sy[o] += y; ct[o]++; const S = nat[o]; seen[o]++; if (S.sample.length < 64) S.sample.push(i); else if (rnd() * seen[o] < 64) S.sample[(rnd() * 64) | 0] = i;
      if (distC[i] === 0) { cseen[o]++; if (S.coast.length < 32) S.coast.push(i); else if (rnd() * cseen[o] < 32) S.coast[(rnd() * 32) | 0] = i; } }
    const r = x < W - 1 ? owner[i + 1] : -2, d = i < N - W ? owner[i + W] : -2;
    for (const q of [r, d]) { if (q === -2 || q === o) continue; if (o >= 0) adj[o][q] = (adj[o][q] || 0) + 1; if (q >= 0) adj[q][o] = (adj[q][o] || 0) + 1; }
  }
  cent = nat.map((N_, k) => ct[k] ? { x: sx[k] / ct[k], y: sy[k] / ct[k] } : null);
  nat.forEach((N_, k) => { const c = cent[k]; if (!c) return; let i = Math.round(c.y) * W + Math.round(c.x); if (owner[i] !== k) { if (N_.labelT >= 0 && owner[N_.labelT] === k) i = N_.labelT; else { let bd = 1e9; for (const s of N_.sample) { const dx = tx(s) - c.x, dy = ty(s) - c.y, d2 = dx * dx + dy * dy; if (d2 < bd) { bd = d2; i = s; } } } } N_.labelT = i; });
  for (let a = 0; a < n; a++) { if (!nat[a].alive) continue; for (let b = a + 1; b < n; b++) { if (!nat[b].alive) continue; let d = 0; const t = tie[a * n + b]; if (adj[a][b]) d -= .05; if (t & 1) d += .12; if (t & 2) d += .15; if (t & 4) d += .15; if (sameAlly(a, b)) d += .2; if (atWar(a, b)) d -= .3; if (hasLink(a, b)) d += .12; d -= rel[a * n + b] * .002; if (d) addRel(a, b, d); } }
  if (relDirty) { relDirty = false; paintAllOwn(); }
}

// ---------------- tick ----------------
function tick(dt) {
  time += dt; for (let k = 0; k < warT.length; k++) if (warT[k] > 0) { warT[k] -= dt; if (warT[k] <= 0) relDirty = true; }
  aggregate();
  for (const N_ of nat) { if (!N_.alive) continue; const st = stats(N_); N_.troops = Math.min(st.maxT, N_.troops + st.troopInc * dt); N_.money += st.moneyInc * dt; N_.mInc = st.moneyInc; N_.pInc = st.popInc; N_.pop = st.pop; N_.peak = Math.max(N_.peak, N_.tiles); }
  for (const b of bld) { if (b.dead) continue; if (b.hp < maxHP(b)) b.hp = Math.min(maxHP(b), b.hp + maxHP(b) * .003 * dt); if (b.type === 'city') { const pl = b.lvl; b.pop = Math.min(POP_CAP, b.pop + cityGrow(b) * dt); b.lvl = cityLvl(b.pop); if (b.lvl !== pl) b.hp += 150; if ((b.lots ? Math.min(cityTarget(b), b.lots.length) : -1) !== b.cityB.length || b.lvl !== pl) syncCity(b, true); if (b.lvl !== pl) { netDirty = true; if (b.owner === me) note('🏙️', `City grew to level ${b.lvl}`, 'More troops and a higher army limit.', null, 4, 'good'); } } if (b.cd > 0) b.cd -= dt; }
  for (const m of missiles) { if (m.done) continue; m.t += dt; if (m.icp && m.t >= m.dur * .62) { m.done = true; fxMissileEnd(m, true); if (m.target === me) note('🛡️', 'Missile intercepted', 'Your air defence shot it down.', null, 4, 'good'); else if (m.owner === me) note('🛡️', 'Missile intercepted', `${nat[m.target].name}'s air defence stopped it.`, null, 4, 'bad'); } else if (m.t >= m.dur) { m.done = true; impact(m); fxMissileEnd(m, false); } }
  missiles = missiles.filter(m => !m.done);
  stepAttacks(dt); stepShips(dt);
  for (const B of nat) { if (!B.alive || B.me) continue;
    B.next -= dt; if (B.next <= 0) { B.next = (1.2 + rnd() * 2.2) * DIFF[cfg.diff].think; thinkWar(B); }
    B.eco -= dt; if (B.eco <= 0) { B.eco = 2.5 + rnd() * 2.5; thinkEco(B); }
    B.dip -= dt; if (B.dip <= 0) { B.dip = 5 + rnd() * 5; thinkDip(B); }
    B.nav -= dt; if (B.nav <= 0) { B.nav = 6 + rnd() * 6; thinkNavy(B); } }
}

// ======================= RENDERING =======================
let renderer, scene, camera, controls, terrain, water, sun, hemi, clouds = [], netMesh = null, mGroup, fxGroup, shipGroup;
const MAT = {}, GEO = {}, TMP = new THREE.Vector3(), TMP2 = new THREE.Vector3(), TMPM = new THREE.Matrix4(), TMPQ = new THREE.Quaternion(), TMPS = new THREE.Vector3(), TMPC = new THREE.Color(), TMPW = new THREE.Color(1, 1, 1);
const U = { uTime: { value: 0 } };
function initGL() {
  renderer = new THREE.WebGLRenderer({ canvas: $('#gl'), antialias: true, powerPreference: 'high-performance' });
  renderer.setPixelRatio(Math.min(2, devicePixelRatio || 1)); renderer.setSize(innerWidth, innerHeight); renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  renderer.toneMapping = THREE.ACESFilmicToneMapping; renderer.toneMappingExposure = 1.05;
  scene = new THREE.Scene(); const sky = document.createElement('canvas'); sky.width = 2; sky.height = 256; const sg = sky.getContext('2d'), gr = sg.createLinearGradient(0, 0, 0, 256); gr.addColorStop(0, '#1B263B'); gr.addColorStop(.55, '#4f7f95'); gr.addColorStop(1, '#a9c9cf'); sg.fillStyle = gr; sg.fillRect(0, 0, 2, 256);
  scene.background = new THREE.CanvasTexture(sky); scene.background.colorSpace = THREE.SRGBColorSpace; scene.fog = new THREE.Fog(0x8fb4bd, 400, 1400);
  camera = new THREE.PerspectiveCamera(38, innerWidth / innerHeight, .5, 4000);
  controls = new MapControls(camera, renderer.domElement); controls.enableDamping = true; controls.dampingFactor = .09; controls.screenSpacePanning = false; controls.zoomToCursor = true;
  controls.maxPolarAngle = 1.2; controls.minDistance = 9; controls.zoomSpeed = 1.15; controls.rotateSpeed = .6; controls.panSpeed = 1.1;
  hemi = new THREE.HemisphereLight(0xe8f4ff, 0x3b4a3a, .8); scene.add(hemi);
  const pm = new THREE.PMREMGenerator(renderer); scene.environment = pm.fromScene(new RoomEnvironment(), .04).texture; scene.environmentIntensity = .45; pm.dispose();
  sun = new THREE.DirectionalLight(0xfff0d8, 2.2); sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.bias = -.0008; sun.shadow.normalBias = .02; scene.add(sun); scene.add(sun.target);
  mGroup = new THREE.Group(); fxGroup = new THREE.Group(); shipGroup = new THREE.Group(); scene.add(mGroup, fxGroup, shipGroup);
  GEO.box = new THREE.BoxGeometry(1, 1, 1); GEO.cyl = new THREE.CylinderGeometry(.5, .5, 1, 12); GEO.hex = new THREE.CylinderGeometry(1, 1.06, 1, 6); GEO.cone = new THREE.ConeGeometry(.5, 1, 10); GEO.sph = new THREE.SphereGeometry(.5, 14, 10); GEO.dish = new THREE.SphereGeometry(.5, 14, 6, 0, Math.PI * 2, 0, Math.PI / 2.4);
  GEO.hull = (() => { const s = new THREE.Shape(); s.moveTo(-1, -.32); s.lineTo(.7, -.32); s.lineTo(1.15, 0); s.lineTo(.7, .32); s.lineTo(-1, .32); s.lineTo(-1.08, 0); s.closePath(); const g = new THREE.ExtrudeGeometry(s, { depth: .32, bevelEnabled: true, bevelSize: .04, bevelThickness: .04, bevelSegments: 1 }); g.rotateX(-Math.PI / 2); g.translate(0, -.05, 0); return g; })();
  const std = (c, r = .8, m = 0) => new THREE.MeshStandardMaterial({ color: new THREE.Color(css(c)), roughness: r, metalness: m });
  MAT.wall = std(PAL.ivory, .85); MAT.dark = std([60, 72, 92], .75); MAT.metal = std([160, 172, 180], .4, .5); MAT.pad = std([92, 104, 96], .95); MAT.mil = std([66, 92, 88], .8); MAT.glass = std([120, 180, 190], .25, .2); MAT.glass.emissive = new THREE.Color(0x0b2a33);
  MAT.wood = std([150, 120, 90], .9); MAT.asph = std([86, 92, 100], .95); MAT.conc = std([176, 178, 172], .9); MAT.roof = std([198, 204, 206], .55, .3); MAT.roofG = std([120, 150, 160], .45, .3); MAT.brick = std([150, 96, 78], .85); MAT.mil2 = std([104, 116, 98], .95); MAT.coralM = std(PAL.coral, .5); MAT.cont1 = std([42, 157, 143], .6); MAT.cont2 = std([231, 111, 81], .6); MAT.cont3 = std([200, 205, 210], .6); MAT.tankM = new THREE.MeshStandardMaterial({ vertexColors: true, roughness: .55, metalness: .3 });
  GEO.ring = (() => { const g = new THREE.TorusGeometry(1, .025, 4, 6); g.rotateX(Math.PI / 2); g.rotateY(Math.PI / 6); return g; })(); GEO.prism = (() => { const g = new THREE.CylinderGeometry(.5, .5, 1, 3, 1); g.rotateZ(Math.PI / 2); g.rotateX(Math.PI / 6); g.scale(1, .9, 1); return g; })(); GEO.hangar = (() => { const g = new THREE.CylinderGeometry(1, 1, 2, 16, 1, false, 0, Math.PI); g.rotateZ(Math.PI / 2); g.rotateY(Math.PI / 2); return g; })(); MAT.gold = std(PAL.gold, .5, .2); MAT.hullM = std([86, 98, 112], .5, .35);
  // unit instancing (soldiers, tanks) — pooled
  const soldierG = new THREE.CapsuleGeometry(.09, .22, 2, 6); soldierG.translate(0, .2, 0);
  GEO.tank = makeTankGeo();
  UNITS.sol = new THREE.InstancedMesh(soldierG, new THREE.MeshStandardMaterial({ roughness: .8 }), UNITS.MAXS); UNITS.tank = new THREE.InstancedMesh(GEO.tank, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: .55, metalness: .3 }), UNITS.MAXT);
  for (const k of ['sol', 'tank']) { UNITS[k].count = 0; UNITS[k].castShadow = true; UNITS[k].frustumCulled = false; UNITS[k].instanceMatrix.setUsage(THREE.DynamicDrawUsage); scene.add(UNITS[k]); }
  UNITS.sol.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(UNITS.MAXS * 3), 3); UNITS.tank.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(UNITS.MAXT * 3), 3);
  initFX(); initClouds(); initCity();
  addEventListener('resize', () => { renderer.setSize(innerWidth, innerHeight); camera.aspect = innerWidth / innerHeight; camera.updateProjectionMatrix(); });
}
let vG, VW, VH;
const topH = i => { if (!vG) return 0; const fx = (tx(i) + .5) / W * (VW - 1), fy = (ty(i) + .5) / H * (VH - 1), x0 = Math.floor(fx), y0 = Math.floor(fy), x1 = Math.min(VW - 1, x0 + 1), y1 = Math.min(VH - 1, y0 + 1), ax = fx - x0, ay = fy - y0; return (vG[y0 * VW + x0] * (1 - ax) + vG[y0 * VW + x1] * ax) * (1 - ay) + (vG[y1 * VW + x0] * (1 - ax) + vG[y1 * VW + x1] * ax) * ay; };
const hAtF = (x, y) => topH(clamp(Math.floor(y), 0, H - 1) * W + clamp(Math.floor(x), 0, W - 1));
const wpos = (i, out = new THREE.Vector3()) => out.set(tx(i) - W / 2 + .5, Math.max(0, topH(i)), ty(i) - H / 2 + .5);
function buildTerrain() {
  if (terrain) { scene.remove(terrain); terrain.geometry.dispose(); terrain.material.dispose(); } if (water) { scene.remove(water); water.geometry.dispose(); water.material.dispose(); }
  VW = Math.round(W / 2) + 1; VH = Math.round(H / 2) + 1; const geo = new THREE.PlaneGeometry(W, H, VW - 1, VH - 1); geo.rotateX(-Math.PI / 2); const pos = geo.attributes.position; vG = new Float32Array(VW * VH);
  for (let vy = 0; vy < VH; vy++) for (let vx = 0; vx < VW; vx++) { const X = vx / (VW - 1) * W, Y = vy / (VH - 1) * H; let s = 0, c = 0; for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) { const x = clamp(Math.floor(X + dx), 0, W - 1), y = clamp(Math.floor(Y + dy), 0, H - 1); s += tileH[y * W + x]; c++; } const h = s / c; vG[vy * VW + vx] = h; pos.setY(vy * VW + vx, h); }
  geo.computeVertexNormals();
  const mat = new THREE.MeshStandardMaterial({ map: terrTex, roughness: .93, metalness: 0 });
  mat.onBeforeCompile = sh => {
    Object.assign(sh.uniforms, { uOwn: { value: ownTex }, uHeat: { value: heatTex }, uOv: { value: ovTex }, uTex: { value: new THREE.Vector2(1 / W, 1 / H) }, uTime: U.uTime });
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', `#include <common>
uniform sampler2D uOwn; uniform sampler2D uHeat; uniform sampler2D uOv; uniform vec2 uTex; uniform float uTime;
float hh2(vec2 p){return fract(sin(dot(p,vec2(127.1,311.7)))*43758.5453);}
float vn(vec2 p){vec2 i=floor(p),f=fract(p);f=f*f*(3.-2.*f);return mix(mix(hh2(i),hh2(i+vec2(1,0)),f.x),mix(hh2(i+vec2(0,1)),hh2(i+vec2(1,1)),f.x),f.y);}`)
      .replace('#include <map_fragment>', `
vec3 col = texture2D(map, vMapUv).rgb;
vec2 tc = vMapUv / uTex;
vec2 wp = vec2(vn(tc*.45), vn(tc*.45+17.3)) - .5; vec2 wq = vec2(vn(tc*1.6+5.1), vn(tc*1.6+9.7)) - .5;
vec2 uw = vMapUv + (wp*1.5 + wq*.5) * uTex;
vec4 o = texture2D(uOwn, uw);
float e = .5; vec4 o1 = texture2D(uOwn, uw + vec2(uTex.x*e,0.)), o2 = texture2D(uOwn, uw - vec2(uTex.x*e,0.)), o3 = texture2D(uOwn, uw + vec2(0.,uTex.y*e)), o4 = texture2D(uOwn, uw - vec2(0.,uTex.y*e));
float bd = step(.003, distance(o,o1)+distance(o,o2)+distance(o,o3)+distance(o,o4));
float owned = step(.05, o.a);
col = mix(col, o.rgb, owned * (o.a > .95 ? .62 : .5));
vec3 bc = o.rgb * .42; float bw = .85;
if (o.a > .95) { bc = vec3(1.,.86,.45); bw = .95; }
else if (o.a > .7) { bc = vec3(.91,.37,.25) * (.8 + .2 * sin(uTime * 4.)); }
else if (o.a > .3 && o.a < .45) { bc = vec3(.18,.66,.6); }
col = mix(col, bc, bd * owned * bw);
vec4 hv = texture2D(uHeat, vMapUv);
float pulse = .55 + .45 * sin(uTime * 7. + tc.x * .9 + tc.y * .7);
col += vec3(1., .5, .22) * hv.r * pulse * .5;
float f2 = 1.3; vec4 q1 = texture2D(uOwn, uw + vec2(uTex.x*f2,0.)), q2 = texture2D(uOwn, uw - vec2(uTex.x*f2,0.)), q3 = texture2D(uOwn, uw + vec2(0.,uTex.y*f2)), q4 = texture2D(uOwn, uw - vec2(0.,uTex.y*f2));
float near = step(.003, distance(o,q1)+distance(o,q2)+distance(o,q3)+distance(o,q4));
float zig = abs(fract(tc.x * 1.7 + tc.y * .35 + sin(tc.y * 2.1) * .25) - .5) * 2.;
float tr = (1. - smoothstep(.05, .11, abs(zig - .5))) * near * (1. - bd);
col = mix(col, vec3(.22,.18,.14), tr * hv.g * .8);
col = mix(col, col * .82, hv.g * near * .4);
vec4 ov = texture2D(uOv, vMapUv); col = mix(col, ov.rgb, ov.a * .8);
diffuseColor.rgb *= col;`);
  };
  terrain = new THREE.Mesh(geo, mat); terrain.receiveShadow = true; scene.add(terrain);
  const wg = new THREE.PlaneGeometry(W * 4, H * 4, 1, 1); wg.rotateX(-Math.PI / 2);
  const wm = new THREE.MeshStandardMaterial({ color: 0xffffff, roughness: .22, metalness: .1, transparent: true, opacity: .93 });
  wm.onBeforeCompile = sh => {
    Object.assign(sh.uniforms, { uCoast: { value: coastTex }, uSize: { value: new THREE.Vector2(W, H) }, uTime: U.uTime });
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nvarying vec2 vW;').replace('#include <worldpos_vertex>', '#include <worldpos_vertex>\nvW = (modelMatrix * vec4(position,1.)).xz;');
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying vec2 vW; uniform sampler2D uCoast; uniform vec2 uSize; uniform float uTime;')
      .replace('#include <color_fragment>', `#include <color_fragment>
vec2 cu = (vW + uSize * .5) / uSize; cu.y = 1. - cu.y;
float s = (cu.x < 0. || cu.y < 0. || cu.x > 1. || cu.y > 1.) ? 0. : texture2D(uCoast, cu).r;
vec3 deep = vec3(.07,.15,.26), shal = vec3(.16,.47,.52);
vec3 wc = mix(deep, shal, pow(s, 1.6));
float wv = sin(vW.x * .55 + uTime * 1.1) * sin(vW.y * .6 - uTime * .8);
wc += vec3(.04,.05,.06) * wv * .12;
float foam = smoothstep(.62, .8, s) * (.5 + .5 * sin(uTime * 2.2 + s * 30.));
wc = mix(wc, vec3(.85,.93,.92), foam * .32);
diffuseColor.rgb = wc;`);
  };
  water = new THREE.Mesh(wg, wm); water.position.y = .02; water.receiveShadow = true; scene.add(water);
  const S = Math.max(W, H); controls.maxDistance = S * 1.05; scene.fog.near = S * .9; scene.fog.far = S * 2.4;
  clouds.forEach(c => { c.scale.set(W * 5, H * 5, 1); c.material.map.repeat.set(7, 5); });
  for (const m of meshes.values()) mGroup.remove(m); meshes.clear();
}
// clouds (parallax layers)
function initClouds() {
  const cv = document.createElement('canvas'); cv.width = cv.height = 512; const g = cv.getContext('2d');
  for (let k = 0; k < 70; k++) { const x = Math.random() * 512, y = Math.random() * 512, r = 30 + Math.random() * 70; for (const [ox, oy] of [[0, 0], [512, 0], [-512, 0], [0, 512], [0, -512]]) { const gr = g.createRadialGradient(x + ox, y + oy, 0, x + ox, y + oy, r); gr.addColorStop(0, 'rgba(255,255,255,.55)'); gr.addColorStop(1, 'rgba(255,255,255,0)'); g.fillStyle = gr; g.beginPath(); g.arc(x + ox, y + oy, r, 0, 7); g.fill(); } }
  for (const [h, sp, op] of [[90, .004, .32], [150, .0025, .22]]) { const t = new THREE.CanvasTexture(cv); t.wrapS = t.wrapT = THREE.RepeatWrapping; t.repeat.set(2.2, 1.4); const m = new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.MeshBasicMaterial({ map: t, transparent: true, depthWrite: false, opacity: op, fog: false })); m.rotation.x = -Math.PI / 2; m.position.y = h; m.userData = { sp, op, h }; m.renderOrder = 5; clouds.push(m); scene.add(m); }
}
function updateClouds(dt) { const ch = camera.position.y; for (const c of clouds) { c.material.map.offset.x += c.userData.sp * dt; c.material.map.offset.y += c.userData.sp * .4 * dt; c.material.opacity = c.userData.op * clamp((ch - c.userData.h * 1.5) / (c.userData.h * 1.5), 0, 1); c.visible = c.material.opacity > .01; } }
// ----- building meshes (palette-cohesive) -----
const meshes = new Map();
const natMat = o => { const k = 'n' + o; if (!MAT[k]) MAT[k] = new THREE.MeshStandardMaterial({ color: new THREE.Color(css(nat[o].col)), roughness: .65 }); return MAT[k]; };
function part(geo, mat, sx, sy, sz, x, y, z) { const m = new THREE.Mesh(geo, mat); m.scale.set(sx, sy, sz); m.position.set(x, y + sy / 2, z); m.castShadow = true; m.receiveShadow = true; return m; }
const seedFrom = k => ((k * 9301 + 49297) % 233280) / 233280;
function makeMesh(b) {
  removeMesh(b); if (b.dead || !scene || !vG) return; const g = new THREE.Group(), nm = natMat(b.owner); wpos(b.tile, g.position); const L = b.lvl;
  if (b.type === 'city') {
    syncCity(b, false);
    if (b.capital) { g.add(part(GEO.cyl, MAT.metal, .05, 1.7, .05, .0, .1, 0)); g.add(part(GEO.box, MAT.gold, .55, .34, .03, .28, 1.45, 0)); }
    else g.add(part(GEO.cyl, MAT.metal, .04, 1.1, .04, 0, .1, 0)), g.add(part(GEO.box, nm, .4, .25, .03, .2, .92, 0));
    g.scale.setScalar(1.2); mGroup.add(g); meshes.set(b.id, g); return;
  }
  const rs = seedFrom(b.id * 7 + 3), rot = rs * 6.28;
  if (b.type === 'fact') {
    const halls = 1 + Math.floor(L / 3);
    g.add(part(GEO.box, MAT.asph, 2.4 + halls * .5, .12, 2.2, .2, -.08, 0));
    for (let k = 0; k < halls; k++) { const z = -.6 + k * .62, x = -.25; g.add(part(GEO.box, MAT.wall, 1.5, .5 + L * .03, .5, x, .04, z));
      for (let r = 0; r < 4; r++) { const t = part(GEO.prism, k % 2 ? MAT.roofG : MAT.roof, .36, .2, .5, x - .55 + r * .37, .54 + L * .03, z); g.add(t); } }
    const ch = 1 + Math.floor(L / 3); for (let k = 0; k < ch; k++) { g.add(part(GEO.cyl, MAT.brick, .18, 1 + L * .09, .18, .85, .04, -.6 + k * .4)); g.add(part(GEO.cyl, MAT.dark, .2, .06, .2, .85, 1.04 + L * .09, -.6 + k * .4)); }
    for (let k = 0; k < Math.min(4, Math.floor(L / 2)); k++) g.add(part(GEO.cyl, MAT.metal, .34, .7, .34, 1.35, .04, -.7 + k * .45));
    g.add(part(GEO.box, nm, .5, .06, .3, -.25, .58 + L * .03, .75));
  } else if (b.type === 'port') {
    const w = b.water >= 0 ? wpos(b.water, TMP2) : null; const ang = w ? -Math.atan2(w.z - g.position.z, w.x - g.position.x) : 0;
    const piers = 1 + Math.floor(L / 3), cranes = 1 + Math.floor(L / 4);
    const inner = new THREE.Group(); inner.rotation.y = ang; g.add(inner);
    inner.add(part(GEO.box, MAT.asph, 1.8, .2, 2.2, -.3, -.12, 0)); inner.add(part(GEO.box, MAT.wall, .7, .45, .6, -.7, .08, -.6)); inner.add(part(GEO.box, nm, .74, .06, .64, -.7, .53, -.6));
    for (let p = 0; p < piers; p++) { const z = -.8 + p * (1.6 / Math.max(1, piers - 1 || 1)); inner.add(part(GEO.box, MAT.conc, 2.4 + L * .08, .12, .26, 1.3, -.06, piers === 1 ? 0 : z)); }
    for (let c = 0; c < cranes; c++) { const z = -.5 + c * .5, x = .6 + (c % 2) * .6; inner.add(part(GEO.box, MAT.gold, .07, 1.2 + L * .05, .07, x, .06, z)); inner.add(part(GEO.box, MAT.gold, .07, 1.2 + L * .05, .07, x + .3, .06, z)); inner.add(part(GEO.box, MAT.gold, 1.2, .07, .07, x + .35, 1.24 + L * .05, z)); }
    const CC = [MAT.cont1, MAT.cont2, MAT.cont3, nm]; for (let r = 0; r < Math.min(10, 2 + L); r++) { const x = -.9 + (r % 5) * .28, z = .35 + Math.floor(r / 5) * .3; for (let h = 0; h < 1 + (r * 7 % 3); h++) inner.add(part(GEO.box, CC[(r + h) % 4], .24, .13, .12, x, .08 + h * .13, z)); }
  } else {
    const R = 1 + L * .07; g.add(part(GEO.hex, MAT.mil2, 2.1 * R, .14, 2.1 * R, 0, -.1, 0));
    // perimeter fence
    { const ring = new THREE.Mesh(GEO.ring, MAT.dark); ring.scale.set(1.95 * R, 1, 1.95 * R); ring.position.y = .05; g.add(ring); }
    const hang = 1 + Math.floor(L / 3); for (let k = 0; k < hang; k++) { const hm = new THREE.Mesh(GEO.hangar, MAT.mil); hm.scale.set(.75, .45, .45); hm.position.set(-.9 + k * .62, .04, -.75); hm.castShadow = hm.receiveShadow = true; g.add(hm); }
    for (let k = 0; k < Math.min(6, 1 + Math.floor(L / 2)); k++) g.add(part(GEO.box, MAT.wall, .5, .22, .2, -.9 + (k % 3) * .58, .04, .1 + Math.floor(k / 3) * .3));
    g.add(part(GEO.cyl, MAT.conc, .55, .03, .55, .9, .04, .55)); g.add(part(GEO.box, MAT.gold, .3, .031, .05, .9, .05, .55));
    g.add(part(GEO.cyl, MAT.metal, .04, 1.5 + L * .06, .04, 1.1, .04, -.5)); g.add(part(GEO.box, nm, .45, .28, .03, 1.33, 1.3 + L * .06, -.5));
    for (let k = 0; k < Math.min(4, b.tank); k++) { const t = new THREE.Mesh(GEO.tank, MAT.tankM); t.scale.setScalar(.42); t.position.set(.15 + k * .3, .04, .85); t.rotation.y = -1.57; t.castShadow = true; g.add(t); }
    if (b.msl) for (let k = 0; k < Math.min(3, 1 + Math.floor(b.msl / 3)); k++) { g.add(part(GEO.cyl, MAT.conc, .3, .12, .3, .45 + k * .36, .04, -.15)); g.add(part(GEO.cyl, MAT.wall, .12, .55 + b.msl * .04, .12, .45 + k * .36, .16, -.15)); g.add(part(GEO.cone, MAT.coralM, .12, .2, .12, .45 + k * .36, .71 + b.msl * .04, -.15)); }
    if (b.amd) { g.add(part(GEO.box, MAT.mil, .5, .18, .32, 1.05, .04, .05)); for (let k = 0; k < 2; k++) { const tb = part(GEO.box, MAT.dark, .14, .14, .5, .95 + k * .2, .3, .05); tb.rotation.x = -.6; g.add(tb); } const d = part(GEO.dish, MAT.metal, .5 + b.amd * .03, .3, .5 + b.amd * .03, .6, .7, .55); d.rotation.x = -.7; g.add(part(GEO.cyl, MAT.dark, .06, .66, .06, .6, .04, .55)); g.add(d); }
  }
  g.rotation.y = b.type === 'base' ? rot : b.type === 'fact' ? rot : 0; g.scale.setScalar(.82 * (1 + (L - 1) * .065)); mGroup.add(g); meshes.set(b.id, g);
}
// ---------------- detailed tank (merged, vertex-coloured, used everywhere) ----------------
function makeTankGeo() {
  const P = [], SAND = [.80, .77, .66], SAND2 = [.70, .67, .57], DARK = [.2, .21, .22], MET = [.42, .43, .42];
  const add = (geo, col, tx_ = 0, ty_ = 0, tz = 0, rx = 0, ry = 0, rz = 0) => { geo = geo.index ? geo.toNonIndexed() : geo; geo.deleteAttribute('uv'); if (rx) geo.rotateX(rx); if (ry) geo.rotateY(ry); if (rz) geo.rotateZ(rz); geo.translate(tx_, ty_, tz); const n = geo.attributes.position.count, c = new Float32Array(n * 3); for (let i = 0; i < n; i++) c.set(col, i * 3); geo.setAttribute('color', new THREE.BufferAttribute(c, 3)); P.push(geo); };
  const ext = (pts, depth, bevel = .015) => { const sh = new THREE.Shape(); pts.forEach((p, i) => i ? sh.lineTo(p[0], p[1]) : sh.moveTo(p[0], p[1])); sh.closePath(); const g = new THREE.ExtrudeGeometry(sh, { depth, bevelEnabled: true, bevelSize: bevel, bevelThickness: bevel, bevelSegments: 1 }); g.translate(0, 0, -depth / 2); return g; };
  // tracks + wheels
  for (const z of [-.37, .37]) { add(new THREE.BoxGeometry(1.62, .16, .17), DARK, 0, .09, z); for (let k = 0; k < 6; k++) add(new THREE.CylinderGeometry(.085, .085, .19, 14), MET, -.6 + k * .24, .1, z, Math.PI / 2); add(new THREE.CylinderGeometry(.07, .07, .2, 12), DARK, .78, .13, z, Math.PI / 2); add(new THREE.CylinderGeometry(.07, .07, .2, 12), DARK, -.78, .13, z, Math.PI / 2); }
  // hull (side profile with sloped glacis)
  add(ext([[-.8, .16], [.62, .16], [.84, .26], [.66, .38], [-.8, .38]], .66), SAND, 0, 0, 0);
  // side skirts with panel lines
  for (const z of [-.43, .43]) { add(new THREE.BoxGeometry(1.42, .15, .035), SAND2, -.04, .27, z); for (let k = 0; k < 6; k++) add(new THREE.BoxGeometry(.012, .15, .04), DARK.map(v => v * 1.6), -.66 + k * .24, .27, z); }
  // engine deck + exhausts
  add(new THREE.BoxGeometry(.5, .05, .6), SAND2, -.52, .405, 0); for (let k = 0; k < 4; k++) add(new THREE.BoxGeometry(.4, .012, .02), DARK, -.52, .432, -.21 + k * .14);
  // turret (angular, top view polygon extruded vertically)
  const tur = ext([[-.38, -.27], [.18, -.28], [.36, -.12], [.36, .12], [.18, .28], [-.38, .27], [-.48, .16], [-.48, -.16]], .2, .02); tur.rotateX(-Math.PI / 2); add(tur, SAND, -.05, .5, 0);
  add(new THREE.BoxGeometry(.3, .16, .5), SAND2, -.5, .52, 0); // bustle
  for (let r = 0; r < 2; r++) for (let c = 0; c < 3; c++) { add(new THREE.BoxGeometry(.08, .07, .09), SAND2, .29 + r * .04, .53 + r * .07, -.2 + c * .1 - .0); add(new THREE.BoxGeometry(.08, .07, .09), SAND2, .29 + r * .04, .53 + r * .07, .2 - c * .1); }
  add(new THREE.BoxGeometry(.16, .14, .2), SAND2, .4, .58, 0); // mantlet
  add(new THREE.CylinderGeometry(.03, .036, 1.25, 12), SAND, 1.05, .6, 0, 0, 0, Math.PI / 2); // barrel
  add(new THREE.CylinderGeometry(.05, .05, .14, 12), SAND2, .95, .6, 0, 0, 0, Math.PI / 2); // fume extractor
  add(new THREE.CylinderGeometry(.045, .04, .08, 12), DARK, 1.68, .6, 0, 0, 0, Math.PI / 2); // muzzle
  add(new THREE.CylinderGeometry(.075, .085, .08, 14), SAND2, -.12, .74, .12); add(new THREE.CylinderGeometry(.06, .06, .03, 14), DARK, -.12, .79, .12); // cupola
  add(new THREE.CylinderGeometry(.012, .012, .3, 6), DARK, .05, .8, .12, 0, 0, Math.PI / 2); // MG
  add(new THREE.BoxGeometry(.12, .08, .1), SAND2, .08, .74, -.14); // sight
  for (const z of [-.24, .24]) for (let k = 0; k < 3; k++) add(new THREE.CylinderGeometry(.018, .018, .08, 6), DARK, .18 - k * .05, .66, z, Math.PI / 2.6 * Math.sign(z));
  add(new THREE.CylinderGeometry(.006, .006, .55, 4), DARK, -.5, .87, -.2); add(new THREE.CylinderGeometry(.006, .006, .45, 4), DARK, -.5, .82, .2);
  const g = mergeGeometries(P); g.computeVertexNormals(); return g;
}
// ---------------- cities: instanced street-grid blocks that grow outward ----------------
const CITY = { MAX: 36000, bm: null, lm: null, free: [], next: 0, anim: [], dB: [1e9, -1], dL: [1e9, -1] };
function initCity() {
  const bg = new THREE.BoxGeometry(1, 1, 1); bg.translate(0, .5, 0); const lg = new THREE.BoxGeometry(1, 1, 1); lg.translate(0, .5, 0);
  const bmat = new THREE.MeshStandardMaterial({ roughness: .62, metalness: .05 });
  bmat.onBeforeCompile = sh => {
    sh.vertexShader = sh.vertexShader.replace('#include <common>', '#include <common>\nvarying vec3 vWP; varying vec3 vWN;').replace('#include <begin_vertex>', `#include <begin_vertex>
vec4 wq = vec4(transformed, 1.);
#ifdef USE_INSTANCING
wq = instanceMatrix * wq;
#endif
vWP = (modelMatrix * wq).xyz; vWN = normalize(mat3(modelMatrix) * objectNormal);`);
    sh.fragmentShader = sh.fragmentShader.replace('#include <common>', '#include <common>\nvarying vec3 vWP; varying vec3 vWN;').replace('#include <color_fragment>', `#include <color_fragment>
float side = 1. - step(.5, abs(vWN.y));
float hz = abs(vWN.x) > abs(vWN.z) ? vWP.z : vWP.x;
float wx = step(.42, fract(hz * 13.)), wy = step(.38, fract(vWP.y * 16.));
float win = wx * wy * side;
diffuseColor.rgb = mix(diffuseColor.rgb, vec3(.30,.40,.48), win * .62);
diffuseColor.rgb *= mix(1., .9, step(.5, abs(vWN.y)));
diffuseColor.rgb *= .82 + .18 * smoothstep(0., .6, fract(vWP.y * 1.) );`);
  };
  CITY.bm = new THREE.InstancedMesh(bg, bmat, CITY.MAX); CITY.lm = new THREE.InstancedMesh(lg, new THREE.MeshStandardMaterial({ roughness: .95 }), CITY.MAX);
  for (const m of [CITY.bm, CITY.lm]) { m.count = 0; m.castShadow = m === CITY.bm; m.receiveShadow = true; m.frustumCulled = false; m.instanceMatrix.setUsage(THREE.DynamicDrawUsage); m.instanceColor = new THREE.InstancedBufferAttribute(new Float32Array(CITY.MAX * 3), 3); scene.add(m); }
}
function cityAlloc() { if (CITY.free.length) return CITY.free.pop(); if (CITY.next >= CITY.MAX) return -1; const i = CITY.next++; CITY.bm.count = CITY.lm.count = CITY.next; return i; }
const ZERO = new THREE.Matrix4().makeScale(0, 0, 0);
function cityMark(i) { CITY.dB[0] = Math.min(CITY.dB[0], i); CITY.dB[1] = Math.max(CITY.dB[1], i); }
function cityFree(e) { if (e.i >= 0) { CITY.bm.setMatrixAt(e.i, ZERO); CITY.lm.setMatrixAt(e.i, ZERO); cityMark(e.i); CITY.free.push(e.i); e.i = -1; } }
function clearCity(b) { if (!b.cityB) return; for (const e of b.cityB) cityFree(e); b.cityB.length = 0; CITY.anim = CITY.anim.filter(a => !a.dead); }
const H32 = (a, b) => { let h = Math.imul(a ^ 0x9e3779b9, 0x85ebca6b) ^ Math.imul(b + 0x632be59b, 0xc2b2ae35); h ^= h >>> 13; h = Math.imul(h, 0x27d4eb2f); return ((h ^ h >>> 15) >>> 0) / 4294967296; };
function cityLots(b) {
  if (b.lots) return b.lots; const cx = tx(b.tile) + .5, cy = ty(b.tile) + .5, g = .3, st = .11, L = [];
  for (let j = -15; j <= 15; j++) for (let i = -15; i <= 15; i++) {
    const x = cx + i * g + Math.floor(i / 3) * st, y = cy + j * g + Math.floor(j / 3) * st; const X = Math.floor(x), Y = Math.floor(y); if (X < 0 || Y < 0 || X >= W || Y >= H || owner[Y * W + X] === -2) continue;
    const d = Math.hypot(x - cx, y - cy); L.push({ x, y, d: d + (H32(b.id * 31 + i, j) - .5) * .9, k: L.length, hs: H32(i * 17 + b.id, j * 13) });
  }
  L.sort((a, c) => a.d - c.d); b.lots = L.slice(0, 420); return b.lots;
}
const cityTarget = b => clamp(Math.round(12 + b.pop / 68), 12, Math.min(420, Math.max(12, ((nat[b.owner] && nat[b.owner].tiles) || 50) * 5)));
function cityHeight(b, lot, n) { const down = Math.exp(-lot.d / (1.1 + b.lvl * .16)); let h = .09 + lot.hs * .2 + down * b.lvl * .11 * (.45 + H32(lot.k, 7)); if (b.lvl >= 4 && down > .55 && H32(lot.k, 3) < .4) h *= 1.9; return h; }
function lotIsPark(b, lot, k) { return k > 8 && H32(lot.k, 11) < .07; }
function syncCity(b, animate) {
  if (!CITY.bm || !vG || b.type !== 'city') return; const lots = cityLots(b), target = Math.min(cityTarget(b), lots.length);
  const near = animate && camera.position.distanceTo(wpos(b.tile, TMP2)) < 180;
  while (b.cityB.length > target) cityFree(b.cityB.pop());
  for (let k = 0; k < b.cityB.length; k++) { const e = b.cityB[k]; const nh = e.park ? .05 : cityHeight(b, lots[k], k); if (Math.abs(nh - e.h1) > .01) { e.h0 = e.cur; e.h1 = nh; e.t = 0; if (!near) { e.cur = nh; setCityM(e); } else if (!e.an) { e.an = true; CITY.anim.push(e); } } }
  while (b.cityB.length < target) {
    const k = b.cityB.length, lot = lots[k], i = cityAlloc(); if (i < 0) break; const park = lotIsPark(b, lot, k);
    const e = { i, lot, park, h0: 0, h1: park ? .05 : cityHeight(b, lot, k), cur: 0, t: 0, an: false, gy: Math.max(0, hAtF(lot.x, lot.y)) + .03, fw: .3 * (.6 + H32(lot.k, 5) * .28), fd: .3 * (.6 + H32(lot.k, 9) * .28) };
    const glass = !park && e.h1 > .55 && H32(lot.k, 2) < .55, shade = .86 + H32(lot.k, 4) * .12;
    TMPC.setRGB(park ? .36 : glass ? .62 : shade, park ? .55 : glass ? .74 : shade, park ? .32 : glass ? .8 : shade * .96); CITY.bm.setColorAt(i, TMPC);
    TMPC.setRGB(park ? .38 : .38, park ? .55 : .4, park ? .3 : .43); CITY.lm.setColorAt(i, TMPC);
    TMPM.compose(TMP.set(lot.x - W / 2, e.gy - .02, lot.y - H / 2), TMPQ.identity(), TMPS.set(.42, .05, .42)); CITY.lm.setMatrixAt(i, TMPM);
    if (near) { e.cur = 0; e.an = true; CITY.anim.push(e); } else e.cur = e.h1; setCityM(e); b.cityB.push(e);
  }
  CITY.bm.instanceColor.needsUpdate = true; CITY.lm.instanceColor.needsUpdate = true;
}
function setCityM(e) { const h = Math.max(.001, e.cur); if (e.park) { TMPM.compose(TMP.set(e.lot.x - W / 2, e.gy, e.lot.y - H / 2), TMPQ.identity(), TMPS.set(e.fw * .5, h * 2.4, e.fd * .5)); } else TMPM.compose(TMP.set(e.lot.x - W / 2, e.gy, e.lot.y - H / 2), TMPQ.identity(), TMPS.set(e.fw, h, e.fd)); CITY.bm.setMatrixAt(e.i, TMPM); cityMark(e.i); }
function updateCity(dt) {
  if (!CITY.bm) return; if (CITY.anim.length) { const keep = []; for (const e of CITY.anim) { if (e.i < 0) continue; e.t += dt; const k = Math.min(1, e.t / .9), ez = 1 - Math.pow(1 - k, 3); e.cur = e.h0 + (e.h1 - e.h0) * ez; setCityM(e); if (k < 1) keep.push(e); else e.an = false; } CITY.anim = keep; }
  if (CITY.dB[1] >= 0) { for (const m of [CITY.bm, CITY.lm]) { m.instanceMatrix.clearUpdateRanges(); m.instanceMatrix.addUpdateRange(CITY.dB[0] * 16, (CITY.dB[1] - CITY.dB[0] + 1) * 16); m.instanceMatrix.needsUpdate = true; } CITY.dB = [1e9, -1]; }
}
function resetCity() { if (!CITY.bm) return; CITY.free = []; CITY.next = 0; CITY.anim = []; CITY.bm.count = CITY.lm.count = 0; CITY.dB = [1e9, -1]; }
function removeMesh(b) { const m = meshes.get(b.id); if (m) { mGroup.remove(m); meshes.delete(b.id); } }
// ----- ships -----
const shipMeshes = new Map();
function makeShipMesh(s) {
  removeShipMesh(s); const g = new THREE.Group(), nm = natMat(s.owner);
  if (s.kind === 'war') { const k = .7 + s.lvl * .05; const h = new THREE.Mesh(GEO.hull, MAT.hullM); h.scale.set(k * 1.2, 1, k); h.castShadow = true; g.add(h); g.add(part(GEO.box, nm, .9 * k, .18, .4 * k, -.15, .27, 0)); g.add(part(GEO.box, MAT.wall, .36, .34, .3, -.25, .45, 0));
    for (let t = 0; t < 1 + Math.min(2, (s.lvl / 4) | 0); t++) { g.add(part(GEO.cyl, MAT.dark, .2, .1, .2, .55 - t * .9, .27, 0)); g.add(part(GEO.box, MAT.dark, .4, .05, .05, .75 - t * .9, .33, 0)); } }
  else { const h = new THREE.Mesh(GEO.hull, MAT.wood); h.scale.set(.6, 1, .55); g.add(h); g.add(part(GEO.box, nm, .5, .2, .3, -.1, .25, 0)); }
  g.scale.setScalar(1.5); shipGroup.add(g); shipMeshes.set(s.id, g);
}
function removeShipMesh(s) { const m = shipMeshes.get(s.id); if (m) { shipGroup.remove(m); shipMeshes.delete(s.id); } }
function updateShips(t) { for (const s of ships) { const m = shipMeshes.get(s.id); if (!m) continue; m.position.set(s.x - W / 2, .08 + Math.sin(t / 500 + s.id) * .04, s.y - H / 2); m.rotation.y = -s.heading; m.rotation.z = Math.sin(t / 700 + s.id) * .03; } }
// ----- roads & rail ribbons -----
function buildNetMesh() {
  if (netMesh) { scene.remove(netMesh); netMesh.geometry.dispose(); netMesh = null; } if (!netEdges.length) return;
  const P = [], C = [], I = []; const road = [.85, .82, .72], rail = [.25, .27, .31], tie_ = [.62, .55, .45], link = [.16, .6, .55];
  for (const e of netEdges) {
    const ax = tx(e.a) + .5, ay = ty(e.a) + .5, bx = tx(e.b) + .5, by = ty(e.b) + .5, L = Math.hypot(bx - ax, by - ay); if (L < 1) continue;
    const nx = -(by - ay) / L, ny = (bx - ax) / L, wdt = e.rail ? .2 : .26, steps = Math.ceil(L / .6);
    const curve = (Math.sin(e.a * .37) * .12) * L; // gentle bend
    for (let k = 0; k <= steps; k++) { const t = k / steps, bend = Math.sin(t * Math.PI) * curve, x = ax + (bx - ax) * t + nx * bend, y = ay + (by - ay) * t + ny * bend, h = Math.max(.05, hAtF(x, y)) + .14;
      const col = e.link ? link : e.rail ? (k % 2 ? rail : tie_) : road; const base = P.length / 3;
      P.push(x - W / 2 + nx * wdt, h, y - H / 2 + ny * wdt, x - W / 2 - nx * wdt, h, y - H / 2 - ny * wdt); C.push(...col, ...col);
      if (k > 0) I.push(base - 2, base - 1, base, base - 1, base + 1, base); }
  }
  const g = new THREE.BufferGeometry(); g.setAttribute('position', new THREE.Float32BufferAttribute(P, 3)); g.setAttribute('color', new THREE.Float32BufferAttribute(C, 3)); g.setIndex(I); g.computeVertexNormals();
  netMesh = new THREE.Mesh(g, new THREE.MeshStandardMaterial({ vertexColors: true, roughness: .9, polygonOffset: true, polygonOffsetFactor: -2, side: THREE.DoubleSide })); netMesh.receiveShadow = true; scene.add(netMesh);
}
// ----- FX pools: explosions, smoke, missiles, tracers -----
const POOL = { boom: [], smoke: [], msl: [], shot: [] }; let boomTex, smokeTex;
function radTex(stops) { const c = document.createElement('canvas'); c.width = c.height = 64; const g = c.getContext('2d'), gr = g.createRadialGradient(32, 32, 0, 32, 32, 32); stops.forEach(([o, s]) => gr.addColorStop(o, s)); g.fillStyle = gr; g.fillRect(0, 0, 64, 64); const t = new THREE.CanvasTexture(c); t.colorSpace = THREE.SRGBColorSpace; return t; }
function initFX() {
  boomTex = radTex([[0, 'rgba(255,248,220,1)'], [.25, 'rgba(233,196,106,.95)'], [.55, 'rgba(231,111,81,.6)'], [1, 'rgba(231,111,81,0)']]); smokeTex = radTex([[0, 'rgba(120,124,128,.5)'], [.6, 'rgba(120,124,128,.2)'], [1, 'rgba(120,124,128,0)']]);
  for (let k = 0; k < 90; k++) { const s = new THREE.Sprite(new THREE.SpriteMaterial({ map: boomTex, blending: THREE.AdditiveBlending, depthWrite: false, transparent: true })); s.visible = false; s.userData = { t: 0, life: 0 }; fxGroup.add(s); POOL.boom.push(s); }
  for (let k = 0; k < 90; k++) { const s = new THREE.Sprite(new THREE.SpriteMaterial({ map: smokeTex, depthWrite: false, transparent: true })); s.visible = false; s.userData = { t: 0, life: 0 }; fxGroup.add(s); POOL.smoke.push(s); }
  for (let k = 0; k < 24; k++) { const g = new THREE.Group(); const b = new THREE.Mesh(GEO.cone, new THREE.MeshStandardMaterial({ color: 0xffffff, emissive: new THREE.Color(css(PAL.coral)), emissiveIntensity: 1.5 })); b.scale.set(.45, 1.3, .45); b.rotation.x = Math.PI / 2; g.add(b); const gl = new THREE.Sprite(new THREE.SpriteMaterial({ map: boomTex, blending: THREE.AdditiveBlending, depthWrite: false })); gl.scale.setScalar(2.2); g.add(gl); g.visible = false; fxGroup.add(g); POOL.msl.push(g); }
  for (let k = 0; k < 40; k++) { const geo = new THREE.BufferGeometry(); geo.setAttribute('position', new THREE.Float32BufferAttribute(new Float32Array(6), 3)); const l = new THREE.Line(geo, new THREE.LineBasicMaterial({ color: new THREE.Color(css(PAL.gold)), transparent: true })); l.visible = false; l.userData = { t: 0 }; l.frustumCulled = false; fxGroup.add(l); POOL.shot.push(l); }
}
const take = arr => { for (const o of arr) if (!o.visible) return o; return null; };
function fxBoom(x, y, h, size) { const s = take(POOL.boom); if (s) { s.position.set(x - W / 2, h + .3, y - H / 2); s.userData.t = 0; s.userData.life = .7; s.userData.size = size; s.visible = true; } const m = take(POOL.smoke); if (m) { m.position.set(x - W / 2, h + .4, y - H / 2); m.userData.t = 0; m.userData.life = 2.2; m.userData.size = size * 1.2; m.visible = true; } }
function fxShot(a, b) { const l = take(POOL.shot); if (!l) return; const p = l.geometry.attributes.position; p.setXYZ(0, a.x - W / 2, .5, a.y - H / 2); p.setXYZ(1, b.x - W / 2, .3, b.y - H / 2); p.needsUpdate = true; l.userData.t = 0; l.visible = true; fxBoom(b.x, b.y, 0, .9); }
function fxMissile(m) { const g = take(POOL.msl); m.mesh = g; m.p0 = wpos(m.from); m.p0.y += 2; m.p1 = wpos(m.to); m.apex = 8 + m.p0.distanceTo(m.p1) * .35; if (g) g.visible = true; }
function mPos(m, t, out) { out.lerpVectors(m.p0, m.p1, t); out.y += Math.sin(t * Math.PI) * m.apex; return out; }
function fxMissileEnd(m, icp) { if (m.mesh) m.mesh.visible = false; const p = icp ? mPos(m, m.t / m.dur, TMP) : m.p1; for (let k = 0; k < (icp ? 2 : 5); k++) fxBoom(p.x + W / 2 + (rnd() - .5) * 2, p.z + H / 2 + (rnd() - .5) * 2, p.y, icp ? 2.5 : 3 + m.lvl * .4); }
function updateFX(dt, t) {
  for (const m of missiles) if (m.mesh && !m.done) { const p = mPos(m, m.t / m.dur, TMP); m.mesh.position.copy(p); m.mesh.lookAt(mPos(m, Math.min(1, m.t / m.dur + .02), TMP2)); }
  for (const s of POOL.boom) if (s.visible) { const u = s.userData; u.t += dt; const k = u.t / u.life; if (k >= 1) { s.visible = false; continue; } s.scale.setScalar(u.size * (.4 + k * 1.4)); s.material.opacity = 1 - k; }
  for (const s of POOL.smoke) if (s.visible) { const u = s.userData; u.t += dt; const k = u.t / u.life; if (k >= 1) { s.visible = false; continue; } s.scale.setScalar(u.size * (.5 + k * 1.6)); s.position.y += dt * .8; s.material.opacity = .45 * (1 - k); }
  for (const l of POOL.shot) if (l.visible) { l.userData.t += dt; l.material.opacity = 1 - l.userData.t / .25; if (l.userData.t > .25) l.visible = false; }
}
// ----- front-line units (pooled instancing; only drawn when zoomed in) -----
const UNITS = { MAXS: 900, MAXT: 160, sol: null, tank: null, tur: null, s: [], k: [] };
let unitT = 0, boomT = 0;
function updateUnits(dt, camDist) {
  const show = camDist < 140 && state === 'play';
  if (!show) { UNITS.sol.count = UNITS.tank.count = 0; return; }
  unitT -= dt;
  if (unitT <= 0) { unitT = .35; const S = [], T = [];
    for (const x of atk) { if (x.dead || !x.fr.length) continue; const A = nat[x.a]; const tank = AG[x.a] && AG[x.a].tank > 0; const n = Math.min(x.fr.length * 2, Math.ceil(x.b / 10) + 6);
      for (let k = 0; k < n; k++) { const i = x.fr[(k * 7919) % x.fr.length]; const jit = k >= x.fr.length ? .45 : 0; const X = tx(i) + .5, Y = ty(i) + .5; wpos(i, TMP); if (Math.abs(TMP.x - controls.target.x) > camDist * 1.4 || Math.abs(TMP.z - controls.target.z) > camDist * 1.4) continue;
        let bx = 0, by = 0; for (const [dx, dy] of NB8) { const j = (Y - .5 + dy) * W + (X - .5 + dx); if (j >= 0 && j < N && owner[j] === x.a) { bx += dx; by += dy; } } const L = Math.hypot(bx, by) || 1;
        const o = { x: X + bx / L * (.6 + jit), y: Y + by / L * (.6 + jit), dir: Math.atan2(-by, -bx), col: A.col, me: A.me };
        if (tank && k % 5 === 0) T.push(o); else S.push(o); } }
    UNITS.target = { S: S.slice(0, UNITS.MAXS), T: T.slice(0, UNITS.MAXT) };
    for (let k = 0; k < UNITS.target.S.length && k < 12; k++) if (rnd() < .4) { const o = UNITS.target.S[(rnd() * UNITS.target.S.length) | 0]; fxBoom(o.x + Math.cos(o.dir) * 1.2, o.y + Math.sin(o.dir) * 1.2, hAtF(o.x, o.y), .8 + rnd()); }
  }
  const tg = UNITS.target; if (!tg) return;
  const place = (mesh, list, arr, tur) => { let n = 0; for (let k = 0; k < list.length; k++) { const o = list[k]; let c = arr[k]; if (!c) c = arr[k] = { x: o.x, y: o.y, r: o.dir }; c.x += (o.x - c.x) * Math.min(1, dt * 3); c.y += (o.y - c.y) * Math.min(1, dt * 3); c.r = o.dir;
      const jx = Math.sin(k * 12.9) * .35, jy = Math.cos(k * 7.3) * .35, h = Math.max(0, hAtF(c.x + jx, c.y + jy)); TMP.set(c.x + jx - W / 2, h, c.y + jy - H / 2); TMPQ.setFromAxisAngle(THREE.Object3D.DEFAULT_UP, -c.r); TMPS.setScalar(tur ? .55 : .8);
      TMPM.compose(TMP, TMPQ, TMPS); mesh.setMatrixAt(n, TMPM);  if (mesh.instanceColor) { TMPC.setRGB(o.col[0] / 255, o.col[1] / 255, o.col[2] / 255, THREE.SRGBColorSpace); if (tur) TMPC.lerp(TMPW, o.me ? .45 : .62); else if (!o.me) TMPC.multiplyScalar(.8); mesh.setColorAt(n, TMPC); } n++; }
    mesh.count = n; mesh.instanceMatrix.needsUpdate = true; if (mesh.instanceColor) mesh.instanceColor.needsUpdate = true; };
  place(UNITS.sol, tg.S, UNITS.s); place(UNITS.tank, tg.T, UNITS.k, true);
  boomT -= dt; if (boomT <= 0 && frontEv.length) { boomT = .12; for (let k = 0; k < 2; k++) { const i = frontEv[frontEv.length - 1 - ((rnd() * Math.min(400, frontEv.length)) | 0)]; if (heatData[pix(i)] < 40) continue; wpos(i, TMP); if (Math.abs(TMP.x - controls.target.x) > camDist || Math.abs(TMP.z - controls.target.z) > camDist) continue; fxBoom(tx(i) + .5, ty(i) + .5, TMP.y, 1 + rnd() * 1.6); } }
}
// ray → tile
const RAY = new THREE.Raycaster(), V2 = new THREE.Vector2();
function pickTile(cx, cy) {
  if (!W) return -1; V2.set(cx / innerWidth * 2 - 1, -(cy / innerHeight) * 2 + 1); RAY.setFromCamera(V2, camera); const o = RAY.ray.origin, d = RAY.ray.direction; if (d.y >= 0) return -1; let h = 1, x = 0, z = 0;
  for (let k = 0; k < 5; k++) { const t = (h - o.y) / d.y; x = o.x + d.x * t; z = o.z + d.z * t; const X = Math.floor(x + W / 2), Y = Math.floor(z + H / 2); if (X < 0 || Y < 0 || X >= W || Y >= H) return -1; h = Math.max(0, topH(Y * W + X)); }
  const X = Math.floor(x + W / 2), Y = Math.floor(z + H / 2); return X >= 0 && Y >= 0 && X < W && Y < H ? Y * W + X : -1;
}
function project(v) { TMP2.copy(v).project(camera); return { x: (TMP2.x + 1) / 2 * innerWidth, y: (1 - TMP2.y) / 2 * innerHeight, vis: TMP2.z < 1 && TMP2.z > -1 && TMP2.x > -1.2 && TMP2.x < 1.2 && TMP2.y > -1.2 && TMP2.y < 1.2 }; }
// ----- camera feel -----
const keys = new Set(); let fly = null;
function flyTo(x, z, d, dur = .7) { const off = TMP.copy(camera.position).sub(controls.target); fly = { t: 0, dur, fx: controls.target.x, fz: controls.target.z, tx: x, tz: z, fd: off.length(), td: d ?? off.length() }; }
function camTo(x, z, d) { controls.target.set(x, 0, z); camera.position.set(x, d * .78, z + d * .63); controls.update(); }
function updateCamera(dt) {
  if (fly) { fly.t += dt; const k = Math.min(1, fly.t / fly.dur), e = k < .5 ? 2 * k * k : 1 - Math.pow(-2 * k + 2, 2) / 2; const off = TMP.copy(camera.position).sub(controls.target).normalize();
    controls.target.set(fly.fx + (fly.tx - fly.fx) * e, 0, fly.fz + (fly.tz - fly.fz) * e); camera.position.copy(controls.target).addScaledVector(off, fly.fd + (fly.td - fly.fd) * e); if (k >= 1) fly = null; }
  if (keys.size && !document.activeElement?.matches('input')) { const d = camera.position.distanceTo(controls.target), sp = d * 1.1 * dt; const f = TMP.set(controls.target.x - camera.position.x, 0, controls.target.z - camera.position.z).normalize(), r = TMP2.set(-f.z, 0, f.x);
    let mx = 0, mz = 0; if (keys.has('w') || keys.has('arrowup')) { mx += f.x; mz += f.z; } if (keys.has('s') || keys.has('arrowdown')) { mx -= f.x; mz -= f.z; } if (keys.has('d') || keys.has('arrowright')) { mx += r.x; mz += r.z; } if (keys.has('a') || keys.has('arrowleft')) { mx -= r.x; mz -= r.z; }
    controls.target.x += mx * sp; controls.target.z += mz * sp; camera.position.x += mx * sp; camera.position.z += mz * sp;
    const rot = (keys.has('q') ? 1 : 0) - (keys.has('e') ? 1 : 0); if (rot) { const off = TMP.copy(camera.position).sub(controls.target); off.applyAxisAngle(THREE.Object3D.DEFAULT_UP, rot * dt * 1.4); camera.position.copy(controls.target).add(off); } }
  const cx = clamp(controls.target.x, -W / 2, W / 2), cz = clamp(controls.target.z, -H / 2, H / 2); if (cx !== controls.target.x || cz !== controls.target.z) { camera.position.x += cx - controls.target.x; camera.position.z += cz - controls.target.z; controls.target.x = cx; controls.target.z = cz; }
  const d = camera.position.distanceTo(controls.target), S = Math.min(d * 1.1, 260); sun.position.set(controls.target.x - S * .5, S * 1.2, controls.target.z + S * .4); sun.target.position.copy(controls.target);
  const sc = sun.shadow.camera; if (Math.abs(sc.right - S) > S * .2) { sc.left = -S; sc.right = S; sc.top = S; sc.bottom = -S; sc.far = S * 4; sc.updateProjectionMatrix(); }
}

// ======================= UI / OVERLAYS =======================
const ov = $('#ov'); let lblEls = [], bdgEls = new Map(), bubbles = [], frameN = 0;
function updateLabels() {
  const k = innerHeight / (2 * Math.tan(THREE.MathUtils.degToRad(camera.fov / 2))), showB = camera.position.distanceTo(controls.target) < (innerWidth < 860 ? 70 : 110);
  nat.forEach((n, i) => {
    let el = lblEls[i]; if (!el) { el = document.createElement('div'); el.className = 'lbl'; ov.appendChild(el); lblEls[i] = el; }
    if (!n.alive || n.labelT < 0 || n.tiles < 8 || state === 'menu' || state === 'boot') { el.style.display = 'none'; return; }
    wpos(n.labelT, TMP); TMP.y += 5; const d = camera.position.distanceTo(TMP), px = Math.sqrt(n.tiles) * .3 * k / d; const p = project(TMP);
    if (!p.vis || (px < 9 && !n.me)) { el.style.display = 'none'; return; }
    const fs = clamp(px, 11, 40), cls = 'lbl' + (n.me ? ' me' : me >= 0 && atWar(me, n.id) ? ' war' : ''); if (el.className !== cls) el.className = cls;
    const html = state === 'pick' ? esc(n.name) : `${esc(n.name)}<small style="font-size:${Math.max(10, fs * .52)}px">${fmt(n.troops)}</small>`; if (el._h !== html) { el.innerHTML = html; el._h = html; }
    el.style.display = 'block'; el.style.fontSize = fs + 'px'; el.style.transform = `translate(${p.x}px,${p.y}px) translate(-50%,-50%)`;
  });
  const seen = new Set();
  for (const b of bld) { if (b.dead) continue; seen.add(b.id); let el = bdgEls.get(b.id);
    if (!showB || state !== 'play') { if (el) el.style.display = 'none'; continue; }
    wpos(b.tile, TMP); TMP.y += b.type === 'city' ? 1.6 + b.lvl * .3 : 2.4; const p = project(TMP); if (!p.vis) { if (el) el.style.display = 'none'; continue; }
    if (!el) { el = document.createElement('div'); el.className = 'bdg'; ov.appendChild(el); bdgEls.set(b.id, el); }
    const ic = { city: b.capital ? '★' : '◆', fact: '⚙', port: '⚓', base: '⛨' }[b.type]; const t = `${ic} ${b.lvl}${b.type === 'base' && (b.tank || b.msl || b.amd) ? ` · ${b.tank ? 'T' + b.tank : ''}${b.msl ? ' M' + b.msl : ''}${b.amd ? ' A' + b.amd : ''}` : ''}`;
    if (el._t !== t) { el.textContent = t; el._t = t; el.style.color = b.owner === me ? 'var(--gold)' : 'var(--ivory)'; el.style.borderColor = css(nat[b.owner].col); }
    el.style.display = 'block'; el.style.transform = `translate(${p.x}px,${p.y}px) translate(-50%,-100%)`; }
  for (const [id, el] of bdgEls) if (!seen.has(id)) { el.remove(); bdgEls.delete(id); }
  for (const u of bubbles) { const p = project(u.wp); u.el.style.display = p.vis ? 'grid' : 'none'; u.el.style.transform = `translate(${p.x}px,${p.y}px) translate(-50%,-100%) translateY(${Math.sin(perf / 260 + u.ph) * 5}px) rotate(-45deg)`; }
}
let bubT = 12;
function bubbleTick(dt) {
  bubT -= dt; for (const u of bubbles) { u.ttl -= dt; if (u.ttl <= 0) { u.el.remove(); u.gone = true; } } bubbles = bubbles.filter(u => !u.gone);
  if (bubT > 0 || bubbles.length >= 3) return; bubT = 10 + rnd() * 10; const mine = bld.filter(b => !b.dead && b.owner === me && b.type !== 'base'); if (!mine.length) return;
  const b = mine[(rnd() * mine.length) | 0], val = Math.round(30 + nat[me].mInc * 8 * (b.type === 'city' ? 1 : 1.3)); const el = document.createElement('div'); el.className = 'bub'; el.innerHTML = `<span>+$${val}</span>`;
  const wp = wpos(b.tile); wp.y += 3.8; const u = { el, wp, val, ttl: 10, ph: rnd() * 6 };
  el.onpointerdown = e => { e.stopPropagation(); nat[me].money += val; el.remove(); u.gone = true; fxBoom(tx(b.tile) + .5, ty(b.tile) + .5, wp.y - 1, 1.2); note('💰', `+$${val} collected`, b.type === 'port' ? 'Shipping profits.' : b.type === 'fact' ? 'Export deal from your factory.' : 'City taxes.', null, 2.5, 'good'); };
  ov.appendChild(el); bubbles.push(u);
}
function note(icon, title, text, buttons, ttl = 5, cls = '') {
  const el = document.createElement('div'); el.className = 'nt pn ' + cls; el.innerHTML = `<div class="ni">${icon}</div><div style="flex:1"><b>${esc(title)}</b>${text ? `<p>${esc(text)}</p>` : ''}${buttons ? '<div class="bt"></div>' : ''}</div>`;
  if (buttons) { const bt = el.querySelector('.bt'); for (const [l, f] of buttons) { const b = document.createElement('button'); b.textContent = l; b.onclick = () => { f(); el.remove(); }; bt.appendChild(b); } }
  const nt = $('#notes'); nt.prepend(el); while (nt.children.length > 5) nt.lastChild.remove(); setTimeout(() => { el.style.opacity = 0; setTimeout(() => el.remove(), 500); }, ttl * 1000);
}
function hud() {
  if (me < 0) return; const n = nat[me], st = stats(n);
  $('#rM').textContent = money(n.money); $('#rMi').textContent = `+${st.moneyInc.toFixed(1)}/s`; $('#rT').textContent = fmt(n.troops); $('#rTi').textContent = `/ ${fmt(st.maxT)}`;
  $('#rP').textContent = fmt(st.pop); $('#rPi').textContent = `+${st.popInc.toFixed(0)}/s`; $('#rL').textContent = (n.tiles / landTotal * 100).toFixed(1) + '%'; $('#rLi').textContent = `goal ${(cfg.win * 100) | 0}%`;
  $('#day').textContent = 'Day ' + (Math.floor(time / 3) + 1);
  $('#cC').textContent = money(COST.city(me)); $('#cF').textContent = money(COST.fact(me)); $('#cB').textContent = money(COST.base(me)); $('#cPo').textContent = money(COST.port(me));
  const ms = bld.filter(b => !b.dead && b.owner === me && b.type === 'base' && b.msl), rd = ms.filter(b => b.cd <= 0); $('#cMs').textContent = !ms.length ? 'locked' : rd.length ? 'ready ' + rd.length : Math.ceil(Math.min(...ms.map(b => b.cd))) + 's';
  document.querySelector('.bb[data-m=missile]').classList.toggle('off', !ms.length); const hasPort = countB(me, 'port') > 0; document.querySelector('.bb[data-m=invade]').classList.toggle('off', !hasPort); $('#cIv').textContent = hasPort ? 'by sea' : 'needs port';
  for (const k of ['city', 'fact', 'base', 'port']) document.querySelector(`.bb[data-m=${k}]`).classList.toggle('off', n.money < COST[k](me));
  const c = $('#cease'); if (time < cease) { c.classList.remove('hide'); c.textContent = `Ceasefire · ${Math.ceil(cease - time)}s · build your economy`; } else c.classList.add('hide');
}
let pct = 40; const setPct = v => { pct = clamp(v, 5, 100); $('#pct').value = pct; $('#pv').textContent = pct + '%'; document.querySelectorAll('#qb button').forEach(b => b.classList.toggle('on', +b.dataset.v === pct)); };
$('#pct').oninput = e => setPct(+e.target.value); document.querySelectorAll('#qb button').forEach(b => b.onclick = () => setPct(+b.dataset.v));
function setMode(m) {
  if (m === 'missile' && !bld.some(b => !b.dead && b.owner === me && b.type === 'base' && b.msl)) { note('🚀', 'Missiles locked', 'Build a military base and unlock its missile module.', null, 4); m = null; }
  if (m === 'invade' && !countB(me, 'port')) { note('⚓', 'Needs a port', 'Build a port on your coast to send troops by sea.', null, 4); m = null; }
  mode = mode === m ? null : m; document.querySelectorAll('.bb').forEach(b => b.classList.toggle('on', b.dataset.m === mode));
  const T = { city: 'Click your territory to found a city · Esc to cancel', fact: 'Click your territory to build a factory', port: 'Click a coastal tile of yours to build a port', base: 'Click your territory to build a military base (teal = protection)', missile: 'Click an enemy target inside the coral range', invade: `Click an enemy or empty coast to land ${pct}% of your troops by sea` };
  const h = $('#hint'); if (mode) { h.textContent = T[mode]; h.classList.remove('hide'); } else h.classList.add('hide'); refreshOverlay();
}
document.querySelectorAll('.bb').forEach(b => b.onclick = () => setMode(b.dataset.m));
$('#cP').onclick = togglePause; function togglePause() { paused = !paused; $('#cP').textContent = paused ? '▶' : '❚❚'; $('#cP').classList.toggle('on', paused); }
document.querySelectorAll('.clock [data-s]').forEach(b => b.onclick = () => { speed = +b.dataset.s; document.querySelectorAll('.clock [data-s]').forEach(x => x.classList.toggle('on', x === b)); });
$('#flg').onclick = () => { if (me >= 0 && nat[me].labelT >= 0) { wpos(nat[me].labelT, TMP); flyTo(TMP.x, TMP.z, 70); } };
addEventListener('keydown', e => {
  if (e.target.tagName === 'INPUT') return; const k = e.key.toLowerCase(); if (['w', 'a', 's', 'd', 'q', 'e', 'arrowup', 'arrowdown', 'arrowleft', 'arrowright'].includes(k)) { keys.add(k); e.preventDefault(); }
  if (state !== 'play') return; if (e.key >= '1' && e.key <= '4') setPct([25, 50, 75, 100][e.key - 1]); if (e.code === 'Space') { e.preventDefault(); togglePause(); } if (e.key === 'Escape') { setMode(null); closeSide(); }
  const km = { c: 'city', f: 'fact', p: 'port', b: 'base', m: 'missile', i: 'invade' }[k]; if (km) setMode(km);
});
addEventListener('keyup', e => keys.delete(e.key.toLowerCase())); addEventListener('blur', () => keys.clear());
// ---- side panel ----
function openSide(title, html, p) { panel = p; $('#sT').textContent = title; const sb = $('#sb'), st = sb.scrollTop; const f = document.activeElement && document.activeElement.id; sb.innerHTML = html; sb.scrollTop = st; if (f && $('#' + f)) $('#' + f).focus(); $('#side').classList.remove('hide'); }
function closeSide() { $('#side').classList.add('hide'); panel = null; sel = null; refreshOverlay(); }
$('#sX').onclick = closeSide;
function refreshPanel() { if (!panel) return; const p = panel; if (p.k === 'b') showB(p.b); else if (p.k === 's') showShip(p.s); else if (p.k === 'n') showNation(p.t); else if (p.k === 'land') showLand(p.i); else if (p.k === 'dip') showDip(); else if (p.k === 'ally') showAlly(); else if (p.k === 'rank') showRank(); }
const lvBar = l => `<div class="lv">${Array.from({ length: 10 }, (_, k) => `<i class="${k < l ? 'f' : ''}"></i>`).join('')}</div>`;
const actB = (label, cost, a, cls = '', dis = false, small = '') => `<button class="act ${cls}" data-a="${a}" ${dis ? 'disabled' : ''}><span>${label}${small ? `<small>${small}</small>` : ''}</span>${cost != null ? `<em>${cost}</em>` : ''}</button>`;
const ICO = { tank: '<svg viewBox="0 0 24 24" fill="none" stroke="#E9C46A" stroke-width="2"><rect x="3" y="12" width="18" height="6" rx="3"/><path d="M7 12V9h7v3M14 10h7"/></svg>', msl: '<svg viewBox="0 0 24 24" fill="none" stroke="#E76F51" stroke-width="2"><path d="M12 2c2 2 3 5 3 9v7H9v-7c0-4 1-7 3-9zM9 15l-3 4h3M15 15l3 4h-3"/></svg>', amd: '<svg viewBox="0 0 24 24" fill="none" stroke="#2A9D8F" stroke-width="2"><path d="M4 14a8 8 0 0116 0z"/><path d="M12 14v6M8 21h8M12 6l4-3"/></svg>' };
function showB(b) {
  if (b.dead) return closeSide(); sel = { b }; const n = nat[me], mine = b.owner === me, O = nat[b.owner]; let h = '';
  const ttl = { city: b.capital ? 'Capital city' : 'City', fact: 'Factory', port: 'Port', base: 'Military base' }[b.type];
  h += `<div class="sec"><div class="kv">Owner <b style="color:${css(O.col)}">${esc(O.name)}</b></div><div class="kv">Level <b>${b.lvl} / 10</b></div>${lvBar(b.lvl)}<div class="kv">Structure <b>${fmt(b.hp)} / ${fmt(maxHP(b))}</b></div><div class="prog"><i style="width:${b.hp / maxHP(b) * 100}%;${b.hp < maxHP(b) * .5 ? 'background:var(--coral)' : ''}"></i></div>${b.type === 'city' ? `<div class="kv">Buildings <b>${b.cityB.length}</b></div>` : ''}</div>`;
  if (mine && b.hp < maxHP(b) * .98) h += actB('Repair structure', money(Math.round((maxHP(b) - b.hp) * .6)), 'fix:' + b.id, '', n.money < Math.round((maxHP(b) - b.hp) * .6));
  if (b.type === 'city') {
    const nx = POP_T[b.lvl] ?? POP_CAP, pv = POP_T[b.lvl - 1], pr = b.lvl >= 10 ? 100 : (b.pop - pv) / (nx - pv) * 100;
    h += `<div class="sec"><h4 class="cd">Population</h4><div class="kv">Residents <b>${fmt(b.pop)}</b></div><div class="kv">Growth <b>+${cityGrow(b).toFixed(1)}/s</b></div><div class="prog"><i style="width:${clamp(pr, 0, 100)}%"></i></div><div class="kv" style="font-size:12.5px">${b.lvl >= 10 ? 'Max level reached' : `Next level at ${fmt(nx)} residents`}</div></div><div class="sec"><h4 class="cd">Output</h4><div class="kv">Troops <b>+${cityTroop(b.lvl).toFixed(1)}/s</b></div><div class="kv">Army limit <b>+${fmt(250 * b.lvl)}</b></div><div class="kv">Taxes <b>+$${(.25 * b.lvl).toFixed(2)}/s</b></div></div>`;
    if (mine && b.lvl < 10) h += actB('Fund housing', money(COST.house(b)), 'house:' + b.id, 'g', n.money < COST.house(b), '+20% of the residents needed for the next level');
  } else if (b.type === 'fact') {
    const tr = tradeCount(b.owner); h += `<div class="sec"><h4 class="cd">Trade</h4><div class="kv">Income <b>+$${(factInc(b.lvl) * (1 + .15 * tr)).toFixed(2)}/s</b></div><div class="kv">Trade partners <b>${tr} (+${tr * 15}%)</b></div></div>`;
    if (mine) h += b.lvl < 10 ? actB(`Upgrade to level ${b.lvl + 1}`, money(COST.factUp(b.lvl)), 'fup:' + b.id, 'g', n.money < COST.factUp(b.lvl)) : '<div class="kv">Fully upgraded</div>';
  } else if (b.type === 'port') {
    const my = ships.filter(s => s.port === b && s.kind === 'war'); h += `<div class="sec"><h4 class="cd">Harbour</h4><div class="kv">Shipping income <b>+$${portInc(b.lvl).toFixed(2)}/s</b></div><div class="kv">Warship level cap <b>${b.lvl}</b></div><div class="kv">Warships based here <b>${my.length} / ${b.lvl}</b></div></div>`;
    if (mine) { h += b.lvl < 10 ? actB(`Upgrade port to level ${b.lvl + 1}`, money(COST.portUp(b.lvl)), 'pup:' + b.id, 'g', n.money < COST.portUp(b.lvl), 'More income, higher warship cap') : '';
      h += actB('Build warship', money(COST.ship(me)), 'ship:' + b.id, 'g', n.money < COST.ship(me) || my.length >= b.lvl, my.length >= b.lvl ? 'Upgrade the port for more ships' : 'Sinks enemy transports and warships');
      h += actB(`Invade by sea (${pct}%)`, fmt(n.troops * pct / 100), 'aimInv', 'r', false, 'Then click an enemy coast');
      if (my.length) h += '<div class="sec" style="margin-top:12px"><h4 class="cd">Fleet</h4>' + my.map(s => actB(`Warship · level ${s.lvl}`, `${Math.round(s.hp / shipHP(s.lvl) * 100)}%`, 'selship:' + s.id)).join('') + '</div>'; }
  } else {
    h += `<div class="sec"><h4 class="cd">Defence</h4><div class="kv">Protection radius <b>${baseR(b).toFixed(1)}</b></div><div class="kv">Defence bonus <b>+${Math.round((baseDef(b) - 1) * 100)}%</b></div>${b.amd ? `<div class="kv">Air-defence radius <b>${amdR(b).toFixed(1)}</b></div><div class="kv">Intercept chance <b>${Math.round(amdP(b) * 100)}%</b></div>` : ''}${b.msl ? `<div class="kv">Missile range <b>${mslR(b) | 0}</b></div><div class="kv">Missile <b>${b.cd > 0 ? 'reloading ' + Math.ceil(b.cd) + 's' : 'ready ✓'}</b></div>` : ''}</div>`;
    if (mine) { h += b.lvl < 10 ? actB(`Upgrade base to level ${b.lvl + 1}`, money(COST.baseUp(b.lvl)), 'bup:' + b.id, 'g', n.money < COST.baseUp(b.lvl), 'Bigger radius, stronger defence, higher module cap') : '';
      h += `<div class="sec" style="margin-top:14px"><h4 class="cd">Modules (max = base level)</h4><div class="mods">` + [['tank', 'Tanks', `+${b.tank * 3}% attack`], ['msl', 'Missiles', b.msl ? `range ${mslR(b) | 0}` : 'strike enemies'], ['amd', 'Anti-missile', b.amd ? `${Math.round(amdP(b) * 100)}% stop` : 'shield area']].map(([k, l, d]) => { const lv = b[k], c = COST[k](lv), can = lv < b.lvl && n.money >= c; return `<div class="mod">${ICO[k]}<b>${l} ${lv}</b><small>${d}</small><button data-a="mod:${k}:${b.id}" ${can ? '' : 'disabled'}>${lv >= 10 ? 'MAX' : lv >= b.lvl ? 'Base lvl ' + (lv + 1) : (lv ? 'Upgrade ' : 'Unlock ') + money(c)}</button></div>`; }).join('') + `</div></div>`;
      if (b.msl) h += actB('Launch missile', money(COST.strike(b)), 'aim', 'r', b.cd > 0 || n.money < COST.strike(b), b.cd > 0 ? `Reloading ${Math.ceil(b.cd)}s` : 'Pick a target in the coral range'); }
  }
  if (!mine) { const src = missileSource(b.tile); if (src) h += actB('Missile strike here', money(COST.strike(src)), 'strike:' + b.tile, 'r', nat[me].money < COST.strike(src)); h += actB(`View ${esc(O.name)}`, null, 'nat:' + b.owner); }
  if (mine && !b.capital) h += actB('Demolish', null, 'demo:' + b.id, 'r');
  openSide(ttl, h, { k: 'b', b }); refreshOverlay();
}
function showShip(s) {
  if (s.dead) return closeSide(); sel = { s }; const mine = s.owner === me, n = nat[me]; let h = `<div class="sec"><div class="kv">Owner <b style="color:${css(nat[s.owner].col)}">${esc(nat[s.owner].name)}</b></div>`;
  if (s.kind === 'trans') h += `<div class="kv">Troops aboard <b>${fmt(s.troops)}</b></div><div class="kv">Destination <b>${s.target >= 0 ? esc(nat[s.target].name) : 'empty land'}</b></div></div>`;
  else { h += `<div class="kv">Level <b>${s.lvl} / 10</b></div>${lvBar(s.lvl)}<div class="kv">Hull <b>${fmt(s.hp)} / ${fmt(shipHP(s.lvl))}</b></div><div class="prog"><i style="width:${s.hp / shipHP(s.lvl) * 100}%"></i></div><div class="kv">Firepower <b>${shipAtk(s.lvl)}</b></div><div class="kv">Range <b>${shipRange(s.lvl).toFixed(1)}</b></div></div>`;
    if (mine) { h += `<p style="color:var(--mu);font-size:13.5px;margin-bottom:6px">With the ship selected, click any water tile to move it. It fires automatically at hostile ships and transports in range.</p>`; h += s.lvl < 10 ? actB(`Upgrade to level ${s.lvl + 1}`, money(COST.shipUp(s.lvl)), 'sup:' + s.id, 'g', n.money < COST.shipUp(s.lvl) || s.lvl >= s.port.lvl, s.lvl >= s.port.lvl ? `Needs port level ${s.lvl + 1}` : 'More hull, firepower and range') : ''; h += actB('Repair', money(80 + s.lvl * 30), 'rep:' + s.id, '', s.hp >= shipHP(s.lvl) || n.money < 80 + s.lvl * 30); } }
  openSide(s.kind === 'war' ? 'Warship' : 'Troop transport', h, { k: 's', s });
}
function showLand(i) {
  sel = null; const o = owner[i]; let h = '';
  if (o === me) { h = `<div class="sec"><div class="kv">Terrain <b>${terr[i] ? 'Mountains' : 'Lowland'}</b></div><div class="kv">Coast <b>${portWater(i) >= 0 ? 'yes — port possible' : 'no'}</b></div><div class="kv">Base protection <b>${protOwner[i] === me ? '+' + Math.round((defMul[i] - 1) * 100) + '%' : 'none'}</b></div></div>`;
    h += ['city', 'fact', 'port', 'base'].map(t => canPlace(me, i, t) ? actB('Build ' + { city: 'city', fact: 'factory', port: 'port', base: 'military base' }[t] + ' here', money(COST[t](me)), 'build:' + t + ':' + i, 'g', nat[me].money < COST[t](me)) : '').join('') || '<div class="kv">Too close to another building (min 4 tiles apart).</div>'; openSide('Your territory', h, { k: 'land', i }); }
  else { h = `<div class="sec"><div class="kv">Terrain <b>${terr[i] ? 'Mountains — 70% costlier' : 'Lowland'}</b></div></div>` + actB(`Send ${pct}% troops`, fmt(nat[me].troops * pct / 100), 'atk:-1', 'g', false, 'Claim unowned land'); openSide('Unclaimed land', h, { k: 'land', i }); }
}
function relBar(r) { const w = Math.abs(r) / 2, c = r >= 0 ? 'var(--teal)' : 'var(--coral)'; return `<div class="relb"><i style="left:${r >= 0 ? 50 : 50 - w}%;width:${w}%;background:${c}"></i></div>`; }
const tieIcons = t => `<div class="ties"><span class="${hasTie(me, t, 1) ? 'y' : ''}" title="Embassy">🏛️</span><span class="${hasTie(me, t, 2) ? 'y' : ''}" title="Trade">💱</span><span class="${hasLink(me, t) ? 'y' : ''}" title="Rail link">🚆</span><span class="${hasTie(me, t, 4) ? 'y' : ''}" title="Military pact">🛡️</span><span class="${sameAlly(me, t) ? 'y' : ''}" title="Alliance">⭐</span></div>`;
function showNation(t) {
  if (t === me) return showRank(); const T = nat[t]; if (!T) return; sel = null; const n = nat[me], r = R(me, t), A = allyOf(t), border = !!(adj[me] && adj[me][t]);
  let h = `<div class="sec"><div class="kv">Troops <b>${fmt(T.troops)}</b></div><div class="kv">Territory <b>${(T.tiles / landTotal * 100).toFixed(2)}%</b></div><div class="kv">Cities · Factories · Ports · Bases <b>${countB(t, 'city')} · ${countB(t, 'fact')} · ${countB(t, 'port')} · ${countB(t, 'base')}</b></div><div class="kv">Fleet <b>${ships.filter(s => s.owner === t && s.kind === 'war').length} warships</b></div><div class="kv">Alliance <b>${A ? esc(A.name) : '—'}</b></div>
  <div class="kv">Relations <b style="color:${r >= 0 ? '#7fd6cb' : '#ffb09b'}">${r > 50 ? 'Friendly' : r > 15 ? 'Warm' : r > -15 ? 'Neutral' : r > -50 ? 'Cold' : 'Hostile'} (${r | 0})</b></div>${relBar(r)}<div style="margin-top:10px">${tieIcons(t)}</div>${atWar(me, t) ? '<span class="tag war">AT WAR</span>' : ''}${border ? '<span class="tag">Neighbour</span>' : ''}</div>`;
  if (!T.alive) h += '<div class="kv">This nation has fallen.</div>';
  else {
    h += '<div class="sec"><h4 class="cd">Diplomacy</h4>';
    h += hasTie(me, t, 1) ? actB('Close embassy', null, 'cut:1:' + t, '', false, 'Ends all ties') : actB('Open embassy', money(60), 'prop:dip:' + t, 'g', n.money < 60 || atWar(me, t), 'Relations improve over time');
    h += hasTie(me, t, 2) ? actB('Cancel trade deal', null, 'cut:2:' + t) : actB('Propose trade deal', 'free', 'prop:trade:' + t, 'g', !hasTie(me, t, 1), '+15% factory and port income each');
    h += hasLink(me, t) ? actB('Cut rail link', null, 'unlink:' + t) : actB('Propose rail & road link', 'free', 'prop:link:' + t, 'g', !hasTie(me, t, 2), 'Connect your networks: +$1/s each, faster relations');
    h += hasTie(me, t, 4) ? actB('Cancel military pact', null, 'cut:4:' + t) : actB('Propose military pact', money(120), 'prop:mil:' + t, 'g', !hasTie(me, t, 1) || n.money < 120, 'No attacks between you; they help when you are attacked');
    const mA = allyOf(me); h += sameAlly(me, t) ? '' : actB(mA ? `Invite to ${esc(mA.name)}` : 'Form alliance', null, 'prop:ally:' + t, 'g', !hasTie(me, t, 4) || (mA && mA.members.length >= AMX()), `Needs a military pact · max ${AMX()} members`);
    h += actB('Send aid', money(200), 'gift:' + t, '', n.money < 200, 'Relations +15') + '</div><div class="sec"><h4 class="cd">War</h4>';
    if (sameAlly(me, t)) h += '<div class="kv">You are allies — leave the alliance to attack.</div>'; else if (hasTie(me, t, 4)) h += '<div class="kv">Military pact — cancel it to attack.</div>';
    else { h += actB(atWar(me, t) ? `Attack by land (${pct}%)` : `Declare war & attack (${pct}%)`, fmt(n.troops * pct / 100), 'atk:' + t, 'r', time < cease || !border, !border ? 'No shared land border — use Invade by sea' : time < cease ? 'Ceasefire' : 'Breaks all ties'); if (countB(me, 'port')) h += actB(`Invade by sea (${pct}%)`, fmt(n.troops * pct / 100), 'invN:' + t, 'r', time < cease, 'Lands on their nearest coast'); }
    h += '</div>';
  }
  openSide(T.name, h, { k: 'n', t });
}
let dipQ = '';
function showDip() {
  $('#dD').classList.add('hide'); const nb = adj[me] || {}; let list = nat.filter(x => x.alive && !x.me);
  if (dipQ) list = list.filter(x => x.name.toLowerCase().includes(dipQ)); list.sort((a, b) => (+!!nb[b.id] - +!!nb[a.id]) || (Math.abs(R(me, b.id)) - Math.abs(R(me, a.id))));
  const h = `<input class="inp srch" id="dq" placeholder="Search nations…" value="${esc(dipQ)}"><div class="sec"><div class="kv">Trade partners <b>${tradeCount(me)}</b></div><div class="kv">Rail links <b>${links.filter(l => l.a === me || l.b === me).length}</b></div><div class="kv">Alliance <b>${allyOf(me) ? esc(allyOf(me).name) : '—'}</b></div></div>` + list.slice(0, 60).map(x => { const r = R(me, x.id), A = allyOf(x.id); return `<div class="nat" data-a="nat:${x.id}"><i style="background:${css(x.col)}"></i><div class="nm"><b>${esc(x.name)}</b><small>${r | 0}${nb[x.id] ? ' · neighbour' : ''}${atWar(me, x.id) ? ' · <span style="color:#ffb09b">war</span>' : ''}${A ? ' · ' + esc(A.name) : ''}</small>${relBar(r)}</div>${tieIcons(x.id)}</div>`; }).join('');
  openSide('Diplomacy', h, { k: 'dip' }); const q = $('#dq'); if (q) q.oninput = e => { dipQ = e.target.value.toLowerCase(); showDip(); const qq = $('#dq'); qq.focus(); qq.setSelectionRange(qq.value.length, qq.value.length); };
}
function showAlly() {
  const A = allyOf(me); let h = '';
  if (A) { h += `<div class="sec"><h4 class="cd">${esc(A.name)} · ${A.members.length}/${AMX()}</h4>` + A.members.map(m => `<div class="nat" data-a="nat:${m}"><i style="background:${css(nat[m].col)}"></i><div class="nm"><b>${esc(nat[m].name)}${m === me ? ' (you)' : ''}</b><small>${fmt(nat[m].troops)} troops · ${(nat[m].tiles / landTotal * 100).toFixed(1)}%</small></div></div>`).join('') + '</div>';
    h += `<div class="kv">Alliance territory <b>${(A.members.reduce((q, m) => q + nat[m].tiles, 0) / landTotal * 100).toFixed(1)}%</b></div><div class="sec" style="margin-top:12px"><h4 class="cd">Invite (needs military pact)</h4>` + (nat.filter(x => x.alive && !x.me && !A.members.includes(x.id) && hasTie(me, x.id, 4)).map(x => actB('Invite ' + esc(x.name), null, 'prop:ally:' + x.id, 'g', A.members.length >= AMX())).join('') || '<div class="kv">Sign military pacts in Diplomacy first.</div>') + '</div>' + actB('Leave alliance', null, 'leave', 'r'); }
  else h += `<div class="sec"><p style="color:var(--mu);font-size:14px;line-height:1.5">Alliances hold up to <b style="color:var(--ivory)">${AMX()} members</b>. Members never attack each other, share anti-missile cover and join wars when a member is attacked.</p></div><div class="sec"><h4 class="cd">Create an alliance</h4><input class="inp" id="alN" maxlength="22" placeholder="Alliance name"><div style="height:6px"></div>` + (nat.filter(x => x.alive && !x.me && hasTie(me, x.id, 4) && !allyOf(x.id)).map(x => actB('Found with ' + esc(x.name), null, 'found:' + x.id, 'g')).join('') || '<div class="kv">You need a military pact with a nation outside any alliance.</div>') + '</div>';
  const others = alliances.filter(x => x !== A); if (others.length) h += '<div class="sec"><h4 class="cd">Other alliances</h4>' + others.map(x => `<div style="margin-bottom:8px"><b>${esc(x.name)}</b> <span class="tag al">${x.members.length}/${AMX()}</span><div>${x.members.map(m => `<span class="tag" style="border-left:3px solid ${css(nat[m].col)}">${esc(nat[m].name)}</span>`).join('')}</div>${!A && x.members.length < AMX() ? actB('Request to join', null, 'join:' + alliances.indexOf(x), 'g') : ''}</div>`).join('') + '</div>';
  openSide('Alliance', h, { k: 'ally' });
}
function showRank() { const list = nat.filter(x => x.alive).sort((a, b) => b.tiles - a.tiles), mi = list.indexOf(nat[me]); const show = list.slice(0, 25); if (mi >= 25) show.push(nat[me]);
  openSide('Rankings', show.map(x => `<div class="nat" data-a="nat:${x.id}" style="${x.me ? 'background:rgba(233,196,106,.16)' : ''}"><b style="width:26px;color:var(--mu)">${list.indexOf(x) + 1}</b><i style="background:${css(x.col)}"></i><div class="nm"><b>${esc(x.name)}${x.me ? ' (you)' : ''}</b><small>${fmt(x.troops)} troops · ${countB(x.id, 'city')} cities${allyOf(x.id) ? ' · ' + esc(allyOf(x.id).name) : ''}</small></div><b>${(x.tiles / landTotal * 100).toFixed(1)}%</b></div>`).join(''), { k: 'rank' }); }
$('#tD').onclick = () => panel && panel.k === 'dip' ? closeSide() : showDip(); $('#tA').onclick = () => panel && panel.k === 'ally' ? closeSide() : showAlly(); $('#tL').onclick = () => panel && panel.k === 'rank' ? closeSide() : showRank();
$('#sb').addEventListener('click', e => { const el = e.target.closest('[data-a]'); if (!el || el.disabled) return; doAct(el.dataset.a); });
function doAct(a) {
  const [k, x, y] = a.split(':'), n = nat[me];
  if (k === 'nat') { const T = nat[+x]; if (T && T.labelT >= 0) { wpos(T.labelT, TMP); flyTo(TMP.x, TMP.z); } return showNation(+x); }
  if (k === 'house') { const b = bld[+x], c = COST.house(b); if (n.money < c) return; n.money -= c; const nx = POP_T[b.lvl] ?? POP_CAP; b.pop += (nx - POP_T[b.lvl - 1]) * .2; const l = b.lvl; b.lvl = cityLvl(b.pop); syncCity(b, true); if (l !== b.lvl) { makeMesh(b); netDirty = true; } }
  if (k === 'fup') { const b = bld[+x], c = COST.factUp(b.lvl); if (n.money < c || b.lvl >= 10) return; n.money -= c; levelUp(b); makeMesh(b); netDirty = true; }
  if (k === 'pup') { const b = bld[+x], c = COST.portUp(b.lvl); if (n.money < c || b.lvl >= 10) return; n.money -= c; levelUp(b); makeMesh(b); }
  if (k === 'fix') { const b = bld[+x], c = Math.round((maxHP(b) - b.hp) * .6); if (n.money < c) return; n.money -= c; b.hp = maxHP(b); }
  if (k === 'bup') { const b = bld[+x], c = COST.baseUp(b.lvl); if (n.money < c || b.lvl >= 10) return; n.money -= c; levelUp(b); recomputeProt(); makeMesh(b); }
  if (k === 'mod') { const b = bld[+y], c = COST[x](b[x]); if (n.money < c || b[x] >= b.lvl) return; n.money -= c; b[x]++; makeMesh(b); if (x === 'msl' && b[x] === 1) note('🚀', 'Missiles unlocked', 'Use the Missile tool to strike targets in range.', null, 5, 'good'); }
  if (k === 'ship') { const b = bld[+x], c = COST.ship(me); if (n.money < c || ships.filter(s => s.port === b && s.kind === 'war').length >= b.lvl) return; n.money -= c; const s = spawnShip(me, b, 'war'); note('⚓', 'Warship launched', 'Select it and click water to move.', null, 4, 'good'); return showShip(s); }
  if (k === 'sup') { const s = ships.find(q => q.id === +x); if (!s || s.lvl >= s.port.lvl || n.money < COST.shipUp(s.lvl)) return; n.money -= COST.shipUp(s.lvl); s.lvl++; s.hp = shipHP(s.lvl); makeShipMesh(s); }
  if (k === 'rep') { const s = ships.find(q => q.id === +x); const c = 80 + s.lvl * 30; if (!s || n.money < c) return; n.money -= c; s.hp = shipHP(s.lvl); }
  if (k === 'selship') { const s = ships.find(q => q.id === +x); if (s) { flyTo(s.x - W / 2, s.y - H / 2); return showShip(s); } }
  if (k === 'demo') { destroyB(bld[+x]); return closeSide(); }
  if (k === 'aim') return setMode('missile'); if (k === 'aimInv') return setMode('invade');
  if (k === 'strike') { const src = missileSource(+x); if (src && fireMissile(src, +x)) note('🚀', 'Missile launched', 'Impact in a few seconds.', null, 3); }
  if (k === 'build') { const b = place(me, x, +y); if (b) { note('🏗️', 'Construction complete', '', null, 3, 'good'); return showB(b); } }
  if (k === 'atk') { const t = +x; if (t >= 0) { if (!canAttack(me, t)) return; if (!(adj[me] && adj[me][t])) return note('ℹ️', 'No land border', `Use Invade by sea to reach ${nat[t].name}.`, null, 3); } attackTarget(t); }
  if (k === 'invN') { const T = nat[+x]; if (!T.coast.length) return note('ℹ️', 'Landlocked', `${T.name} has no coast.`, null, 3); let best = -1, bd = 1e9; const ports = bld.filter(b => !b.dead && b.owner === me && b.type === 'port'); for (const L of T.coast) for (const p of ports) { const d = dist(L, p.tile); if (d < bd) { bd = d; best = L; } } doInvade(best); }
  if (k === 'prop') { const t = +y, c = x === 'dip' ? 60 : x === 'mil' ? 120 : 0; if (n.money < c) return; if (accepts(t, me, x)) { n.money -= c; acceptOffer(t, x); } else { addRel(me, t, -3); note('✋', `${nat[t].name} declined`, x === 'ally' ? 'Relations are not strong enough (or they are in another alliance).' : x === 'link' ? 'They need warmer relations and a city of their own.' : 'Improve relations first (embassy, trade, aid).', null, 4, 'bad'); } }
  if (k === 'cut') { setTie(me, +y, +x === 1 ? 7 : +x, false); addRel(me, +y, -10); if (+x === 1) links = links.filter(l => !((l.a === me && l.b === +y) || (l.b === me && l.a === +y))); netDirty = true; }
  if (k === 'unlink') { links = links.filter(l => !((l.a === me && l.b === +x) || (l.b === me && l.a === +x))); addRel(me, +x, -8); netDirty = true; }
  if (k === 'gift') { if (n.money < 200) return; n.money -= 200; nat[+x].money += 200; addRel(me, +x, 15); note('🎁', 'Aid delivered', `${nat[+x].name} appreciates it.`, null, 3, 'good'); }
  if (k === 'leave') { leaveAlliance(me); paintAllOwn(); note('⭐', 'You left the alliance', '', null, 3); }
  if (k === 'found') { const nm = ($('#alN') && $('#alN').value.trim()) || null; if (accepts(+x, me, 'ally')) { const A = newAlliance(me, +x, nm); paintAllOwn(); note('⭐', `${A.name} founded`, `With ${nat[+x].name}.`, null, 4, 'good'); } else note('✋', `${nat[+x].name} declined`, 'Relations must be above 40.', null, 4, 'bad'); }
  if (k === 'join') { const A = alliances[+x]; if (!A) return; const avg = A.members.reduce((q, m) => q + R(me, m), 0) / A.members.length; if (A.members.length < AMX() && avg > 35) { joinAlliance(me, A); paintAllOwn(); note('⭐', `Joined ${A.name}`, '', null, 4, 'good'); } else note('✋', 'Request refused', `Average relations with members must be above 35 (now ${avg | 0}).`, null, 4, 'bad'); }
  refreshPanel();
}
function attackTarget(t) { const n = nat[me]; if (t >= 0 && time < cease) return note('🕊️', 'Ceasefire', `You can attack nations in ${Math.ceil(cease - time)}s. Build your economy first.`, null, 3); const amt = n.troops * pct / 100; if (amt < 1) return note('ℹ️', 'Not enough troops', '', null, 2); launch(me, t, amt); }
function doInvade(L) { const r = invade(me, L, nat[me].troops * pct / 100); const M = { ok: ['⚓', 'Fleet underway', 'Your transport is sailing. Protect it with warships.'], blocked: ['🕊️', 'Not allowed', time < cease ? 'Ceasefire is still on.' : 'You have a pact or alliance with them.'], inland: ['ℹ️', 'Pick a coastal tile', 'Troops must land on a coast.'], noport: ['⚓', 'No route', 'None of your ports share a sea with that coast.'], nopath: ['⚓', 'No sea route found', ''], bad: ['ℹ️', 'Invalid target', ''] }[r]; note(M[0], M[1], M[2], null, 4, r === 'ok' ? 'good' : ''); if (r === 'ok') setMode(null); }
// ---------------- input ----------------
let hoverTile = -1, down = null, perf = 0, lastHover = 0;
const cvs = $('#gl');
cvs.addEventListener('pointerdown', e => { down = { x: e.clientX, y: e.clientY, t: performance.now(), b: e.button }; fly = null; });
cvs.addEventListener('pointerup', e => { if (!down) return; const mv = Math.abs(e.clientX - down.x) + Math.abs(e.clientY - down.y); if (mv < 7 && down.b === 0 && performance.now() - down.t < 600) onClick(e.clientX, e.clientY); down = null; });
cvs.addEventListener('dblclick', e => { const i = pickTile(e.clientX, e.clientY); if (i >= 0) { wpos(i, TMP); flyTo(TMP.x, TMP.z, Math.max(25, camera.position.distanceTo(controls.target) * .55)); } });
cvs.addEventListener('pointermove', e => { if (e.pointerType !== 'mouse') return; const t = performance.now(); if (t - lastHover < 40) return; lastHover = t; onHover(e.clientX, e.clientY); });
cvs.addEventListener('pointerleave', () => { $('#tip').style.display = 'none'; }); cvs.addEventListener('contextmenu', e => e.preventDefault());
function shipAt(cx, cy) { let best = null, bd = 26; for (const s of ships) { TMP.set(s.x - W / 2, .3, s.y - H / 2); const p = project(TMP); if (!p.vis) continue; const d = Math.hypot(p.x - cx, p.y - cy); if (d < bd) { bd = d; best = s; } } return best; }
function bordersNow(a, t) { return !!(adj[a] && adj[a][t]); }
function onClick(cx, cy) {
  const i = pickTile(cx, cy);
  if (state === 'pick') { if (i < 0 || owner[i] < 0) return; return begin(owner[i]); }
  if (state !== 'play') return;
  if (!mode) { const s = shipAt(cx, cy); if (s) return showShip(s); }
  if (i < 0) return; const o = owner[i];
  if (sel && sel.s && sel.s.owner === me && sel.s.kind === 'war' && !mode && o === -2) { if (orderShip(sel.s, i)) { note('⚓', 'Course set', '', null, 1.5); fxBoom(tx(i) + .5, ty(i) + .5, 0, .6); } else note('ℹ️', 'Unreachable', 'That water is not connected to this ship\'s sea.', null, 3); return; }
  if (['city', 'fact', 'base', 'port'].includes(mode)) { const b = place(me, mode, i); if (b) { setMode(null); showB(b); } else note('ℹ️', 'Cannot build here', owner[i] !== me ? 'Build on your own territory.' : nat[me].money < COST[mode](me) ? 'Not enough money.' : mode === 'port' && portWater(i) < 0 ? 'Ports must touch the open sea.' : 'Too close to another building.', null, 3); return; }
  if (mode === 'missile') { if (o < 0 || o === me) return note('ℹ️', 'Pick an enemy tile', '', null, 2); if (!canAttack(me, o)) return note('ℹ️', 'Not allowed', 'You have a pact or alliance with them.', null, 3); const src = missileSource(i); if (!src) return note('ℹ️', 'Out of range', 'Target must be inside a ready base\'s coral range.', null, 3); if (nat[me].money < COST.strike(src)) return note('ℹ️', 'Not enough money', '', null, 2); if (fireMissile(src, i)) { note('🚀', 'Missile launched', `Target: ${nat[o].name}`, null, 3); setMode(null); } return; }
  if (mode === 'invade') { if (o === me || o === -2) return note('ℹ️', 'Pick an enemy coast', '', null, 2); const L = nearestCoastTile(i); if (L < 0) return note('ℹ️', 'Pick a coastal tile', 'Click close to their shoreline.', null, 3); return doInvade(L); }
  if (o === -2) { closeSide(); return; }
  for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) { const j = i + dy * W + dx; if (j >= 0 && j < N && bAt[j] >= 0 && owner[j] === o) { if (o === me) return showB(bld[bAt[j]]); } }
  if (o === me) return showLand(i);
  if (o === -1) { if (!bordersNow(me, -1)) return showLand(i); attackTarget(-1); return showLand(i); }
  if (bAt[i] >= 0) showB(bld[bAt[i]]); else showNation(o);
  const tied = hasTie(me, o, 7) || sameAlly(me, o); if (!tied && canAttack(me, o) && bordersNow(me, o)) attackTarget(o);
}
function onHover(cx, cy) {
  const i = pickTile(cx, cy), tp = $('#tip'); if (i !== hoverTile) { hoverTile = i; if (mode) refreshOverlay(); }
  if (i < 0 || (state !== 'play' && state !== 'pick')) { tp.style.display = 'none'; return; } const o = owner[i]; if (o === -2) { tp.style.display = 'none'; return; }
  let h; if (o === -1) h = `<b>Unclaimed land</b><span>${terr[i] ? 'Mountains · costly' : 'Lowland'}</span>`;
  else { const n = nat[o]; if (state === 'pick') { const st = '★'.repeat(stars(n)) + '☆'.repeat(5 - stars(n)); h = `<b style="color:var(--gold)">${esc(n.name)}</b><span>Difficulty ${st}</span><span>${(n.tiles / landTotal * 100).toFixed(2)}% of the map · ${n.coast.length ? 'coastal' : 'landlocked'}</span>`; }
    else h = `<b style="color:${css(n.col)}">${esc(n.name)}${n.me ? ' (you)' : ''}</b><span>${fmt(n.troops)} troops${protOwner[i] === o && defMul[i] > 1 ? ' · base +' + Math.round((defMul[i] - 1) * 100) + '%' : ''}${!n.me && sameAlly(me, o) ? ' · ally' : ''}${!n.me && atWar(me, o) ? ' · at war' : ''}</span>`; }
  if (bAt[i] >= 0) { const b = bld[bAt[i]]; h += `<span>${{ city: 'City', fact: 'Factory', port: 'Port', base: 'Military base' }[b.type]} · level ${b.lvl}</span>`; }
  tp.innerHTML = h; tp.style.display = 'block'; tp.style.left = Math.min(innerWidth - tp.offsetWidth - 8, cx + 14) + 'px'; tp.style.top = (cy + 16) + 'px';
}
// ---------------- FTUE ----------------
const TUT = [
  { h: 'Fund your war chest', p: 'Press F (or the Factory button) and click inside your country. Factories earn money every second.', ok: () => countB(me, 'fact') >= 1 },
  { h: 'Grow your people', p: 'Found a second city (C) or open your capital and Fund housing. Bigger cities train more troops.', ok: () => countB(me, 'city') >= 2 || bld.some(b => b.owner === me && b.capital && b.lvl >= 2) },
  { h: 'Make a friend', p: 'Open Diplomacy (top right), pick a neighbour and Open an embassy. Friends trade — and don\'t invade.', ok: () => nat.some(x => x.id !== me && hasTie(me, x.id, TIE.DIP)) },
  { h: 'Take ground', p: 'When the ceasefire ends, click a weak neighbour on the map. Your troops push along the whole border. Use 1–4 to choose how many to send.', ok: () => attacked && time > cease },
  { h: 'Guard the frontier', p: 'Build a Military Base (B) near a border. Its teal circle makes your land costlier to invade and unlocks tanks, missiles and air defence.', ok: () => countB(me, 'base') >= 1 },
  { h: 'Rule the waves', p: 'Build a Port (P) on your coast, then a warship from the port panel. Use Invade (I) to land troops overseas.', ok: () => countB(me, 'port') >= 1 || !nat[me].coast.length },
];
let tutStep = -1;
function tutStart() { try { if (localStorage.getItem('dom_tut') === 'done') return; } catch (e) { } tutStep = 0; tutRender(); }
function tutRender() { const t = $('#tut'); if (tutStep < 0 || tutStep >= TUT.length) { t.classList.add('hide'); return; } const s = TUT[tutStep]; t.classList.remove('hide'); $('#tuS').textContent = `Field manual · ${tutStep + 1} / ${TUT.length}`; $('#tuH').textContent = s.h; $('#tuP').textContent = s.p; $('#tuD').innerHTML = TUT.map((_, k) => `<i class="${k <= tutStep ? 'f' : ''}"></i>`).join(''); $('#tuK').textContent = ''; }
function tutTick() { if (tutStep < 0 || tutStep >= TUT.length || state !== 'play') return; if (TUT[tutStep].ok()) { tutStep++; if (tutStep >= TUT.length) { tutDone(); note('🎖️', 'Training complete', 'You know the essentials. Now conquer.', null, 6, 'good'); } else { tutRender(); note('✔', 'Objective complete', TUT[tutStep - 1].h, null, 2.5, 'good'); } } }
function tutDone() { tutStep = -1; $('#tut').classList.add('hide'); try { localStorage.setItem('dom_tut', 'done'); } catch (e) { } }
$('#tuX').onclick = tutDone;
// ---------------- flow ----------------
function setupMenu() {
  document.querySelectorAll('.seg').forEach(s => s.querySelectorAll('button').forEach(b => b.onclick = () => { s.querySelectorAll('button').forEach(x => x.classList.toggle('on', x === b)); const v = b.dataset.v; cfg[s.dataset.k] = isNaN(+v) ? v : +v; if (s.dataset.k === 'map') previewMap(); }));
  $('#start').onclick = () => { $('#menu').classList.add('hide'); $('#bfT').textContent = MAPS[cfg.map].name; $('#bfW').textContent = Math.round(cfg.win * 100) + '%'; $('#brief').classList.remove('hide'); };
  $('#bfGo').onclick = () => { $('#brief').classList.add('hide'); showChoose(); };
  $('#chQ').oninput = renderChoose; document.querySelectorAll('#chS button').forEach(x => x.onclick = () => { document.querySelectorAll('#chS button').forEach(y => y.classList.toggle('on', y === x)); chSort = x.dataset.v; renderChoose(); });
  $('#chMap').onclick = () => { $('#choose').classList.add('hide'); startPick(); };
  $('#chL').addEventListener('click', e => { const el = e.target.closest('[data-n]'); if (!el) return; $('#choose').classList.add('hide'); state = 'pick'; begin(+el.dataset.n); });
  $('#again').onclick = () => location.reload();
}
function resetWorld() {
  nat = []; atk = []; bld = []; missiles = []; alliances = []; ships.forEach(removeShipMesh); ships = []; links = []; netEdges = []; frontEv = []; time = 0; me = -1; mode = null; sel = null; panel = null; attacked = false;
  lblEls.forEach(e => e.remove()); lblEls = []; bdgEls.forEach(e => e.remove()); bdgEls.clear(); bubbles.forEach(u => u.el.remove()); bubbles = []; cent = []; adj = []; heatList = []; ovList = [];
  Object.keys(MAT).filter(k => k[0] === 'n').forEach(k => { MAT[k].dispose(); delete MAT[k]; }); if (netMesh) { scene.remove(netMesh); netMesh.geometry.dispose(); netMesh = null; } UNITS.s.length = 0; UNITS.k.length = 0; UNITS.target = null; resetCity();
}
let previewKey = null;
function previewMap() { if (previewKey === cfg.map) return; previewKey = cfg.map; resetWorld(); genMap(cfg.map); buildTextures(); heatSet = new Uint8Array(N); setupNations(); buildTerrain(); paintAllOwn(); camTo(0, H * .05, Math.max(W, H) * .62); }
function setupNations() {
  const cnt = new Map(); for (let i = 0; i < N; i++) if (country[i] >= 0) cnt.set(country[i], (cnt.get(country[i]) || 0) + 1);
  const idx = new Map(); const ids = [...cnt.entries()].filter(([, c]) => c >= mapM.minT).sort((a, b) => b[1] - a[1]);
  ids.forEach(([cid, c], k) => { idx.set(cid, k); const h = (k * 137.508 + 190) % 360; const col = hsl(h, 22 + (k * 7) % 18, 52 + (k * 11) % 16); nat.push(mkNation(FEATURES[cid].properties.name, col, false, c)); });
  for (let i = 0; i < N; i++) { const c = country[i]; if (c >= 0 && idx.has(c)) { owner[i] = idx.get(c); nat[owner[i]].tiles++; nat[owner[i]].wt += wgt[i]; } }
  for (const n of nat) { n.troops = 120 + n.wt * 2.2; n.money = Math.min(2200, 300 + n.wt * .3); }
  const n = NN(); rel = new Float32Array(n * n); tie = new Uint8Array(n * n); warT = new Float32Array(n * n); for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) { const r = rnd() * 30 - 10; rel[a * n + b] = rel[b * n + a] = r; }
  scan();
}
let chSort = 'size';
const stars = n => n.tiles > 4000 ? 1 : n.tiles > 1500 ? 2 : n.tiles > 600 ? 3 : n.tiles > 200 ? 4 : 5;
function showChoose() { $('#chT').textContent = MAPS[cfg.map].name; $('#chQ').value = ''; renderChoose(); $('#choose').classList.remove('hide'); state = 'choose'; }
function renderChoose() {
  const q = $('#chQ').value.trim().toLowerCase(); let L = nat.filter(n => !q || n.name.toLowerCase().includes(q));
  L.sort(chSort === 'az' ? (a, b) => a.name.localeCompare(b.name) : chSort === 'easy' ? (a, b) => stars(a) - stars(b) || b.tiles - a.tiles : chSort === 'hard' ? (a, b) => stars(b) - stars(a) || a.tiles - b.tiles : (a, b) => b.tiles - a.tiles);
  $('#chL').innerHTML = L.map(n => `<div class="nat" data-n="${n.id}"><i style="background:${css(n.col)}"></i><div class="nm"><b>${esc(n.name)}</b><small>${(n.tiles / landTotal * 100).toFixed(2)}% of the map · ${n.coast.length ? 'coastal' : 'landlocked'} · ${fmt(n.troops)} troops</small></div><span class="st" title="Difficulty">${'★'.repeat(stars(n))}${'☆'.repeat(5 - stars(n))}</span></div>`).join('') || '<div class="kv">No country found.</div>';
}
function startPick() { state = 'pick'; $('#pick').classList.remove('hide'); }
function begin(o) {
  $('#pick').classList.add('hide'); me = o; const P = nat[me]; P.me = true; P.col = PAL.gold.slice(); if (MAT['n' + me]) { MAT['n' + me].dispose(); delete MAT['n' + me]; }
  // tone down nations whose colour is close to gold for figure-ground clarity
  for (const n of nat) if (!n.me && Math.abs(n.col[0] - 233) + Math.abs(n.col[1] - 196) + Math.abs(n.col[2] - 106) < 120) n.col = hsl(200, 20, 55);
  startTiles = P.tiles; P.troops *= 1.15; P.money = Math.max(P.money, 400);
  scan(); for (const N_ of nat) { const c = cent[N_.id]; let best = -1, bd = 1e9; for (const s of N_.sample) { if (!canPlace(N_.id, s, 'city')) continue; const d = c ? (tx(s) - c.x) ** 2 + (ty(s) - c.y) ** 2 - distC[s] * 2 : 0; if (d < bd) { bd = d; best = s; } } if (best >= 0) place(N_.id, 'city', best, true);
    if (N_.tiles > 1800) { const s2 = pickOwn(N_, j => canPlace(N_.id, j, 'city') && dist(j, best) > 25); if (s2 >= 0) place(N_.id, 'city', s2, true); } }
  paintAllOwn(); netDirty = true;
  wpos(P.labelT, TMP); flyTo(TMP.x, TMP.z, clamp(Math.sqrt(P.tiles) * 2.6, 45, 160), 1.2);
  state = 'play'; ['#top', '#build'].forEach(s => $(s).classList.remove('hide')); $('#fn').textContent = P.name;
  note('👑', `Command of ${P.name}`, 'Ceasefire for 30 seconds — build your economy.', null, 7); tutStart();
}
function over(win, msg) {
  if (state !== 'play') return; state = 'over'; const n = nat[me]; $('#eT').textContent = win ? 'Victory' : 'Defeat'; $('#eT').style.color = win ? 'var(--gold)' : 'var(--coral)'; $('#eS').textContent = msg;
  const rank = nat.filter(x => x.alive).sort((a, b) => b.tiles - a.tiles).indexOf(n) + 1;
  $('#eR').innerHTML = `<div><small>Days</small><b>${Math.floor(time / 3) + 1}</b></div><div><small>Peak territory</small><b>${(n.peak / landTotal * 100).toFixed(1)}%</b></div><div><small>Nations conquered</small><b>${n.kills}</b></div><div><small>Final rank</small><b>${rank ? '#' + rank : '—'}</b></div>`;
  setTimeout(() => $('#end').classList.remove('hide'), win ? 500 : 1000);
}
function checkWin() { if (state !== 'play') return; const n = nat[me]; if (n.tiles / landTotal >= cfg.win) return over(true, `${n.name} controls ${(n.tiles / landTotal * 100).toFixed(0)}% of the ${MAPS[cfg.map].name.toLowerCase()}.`); for (const b of nat) if (!b.me && b.alive && b.tiles / landTotal >= cfg.win) return over(false, `${b.name} took ${(cfg.win * 100) | 0}% of the map first.`); if (nat.filter(x => x.alive).length === 1 && n.alive) over(true, 'Every rival nation has fallen.'); }
// ---------------- loop (fixed-step sim, decoupled render) ----------------
let last = performance.now(), acc = 0, scanT = 0, hudT = 0, panT = 0, netT = 0, texT = 0, tutT = 0;
function loop(t) {
  perf = t; const dt = Math.min(.1, (t - last) / 1000); last = t; frameN++; U.uTime.value = t / 1000;
  if (state === 'play' && !paused) { acc += dt * speed; let steps = 0; while (acc >= .1 && steps < 4) { tick(.1); acc -= .1; steps++; scanT += .1; if (scanT >= 1) { scanT = 0; scan(); checkWin(); } } if (steps >= 4) acc = 0; bubbleTick(dt * speed); decayHeat(dt * speed); netT += dt; if (netDirty && netT > 1) { netT = 0; rebuildNet(); } }
  if (state === 'play') { hudT += dt; if (hudT > .25) { hudT = 0; hud(); } panT += dt; if (panT > 1) { panT = 0; if (panel && !document.querySelector('#sb input:focus')) refreshPanel(); } tutT += dt; if (tutT > .5) { tutT = 0; tutTick(); } }
  if (state === 'menu' || state === 'boot') { const a = t / 30000; controls.target.x = Math.sin(a) * W * .12; camera.position.x = controls.target.x; }
  texT += dt; if (texT > 1 / 20) { texT = 0; if (ownDirty && ownTex) { ownTex.needsUpdate = true; ownDirty = false; } if (heatDirty && heatTex) { heatTex.needsUpdate = true; heatDirty = false; } if (ovDirty && ovTex) { ovTex.needsUpdate = true; ovDirty = false; } }
  updateCamera(dt); controls.update(); const cd = camera.position.distanceTo(controls.target);
  updateClouds(dt); updateFX(dt, t); updateCity(dt); updateShips(t); if (UNITS.sol) updateUnits(dt, cd);
  renderer.render(scene, camera); if (W && (frameN & 1) === 0) updateLabels();
  requestAnimationFrame(loop);
}
// ---------------- boot ----------------
(async () => {
  initGL(); setupMenu();
  try { await loadWorld(); } catch (e) { $('#load').innerHTML = '<div>Could not load the world map.<br><small style="font-size:14px;color:var(--mu)">Check your connection and refresh.</small></div>'; return; }
  previewMap(); state = 'menu'; $('#load').classList.add('hide'); $('#menu').classList.remove('hide'); requestAnimationFrame(loop);
})();
window.__dm = { get nat() { return nat; }, get state() { return state; }, get N() { return N; }, get W() { return W; }, get owner() { return owner; }, get bld() { return bld; }, get ships() { return ships; }, get alliances() { return alliances; }, get netEdges() { return netEdges; }, get links() { return links; }, tick, scan, begin, place, invade, fireMissile, showB, showNation, showDip, showAlly, doAct, camTo, flyTo, wpos, setMode, cfg, previewMap, rebuildNet, spawnShip, get time() { return time; }, set time(v) { time = v; }, renderer: () => renderer };
