// Pixel Dominion 3D — original game code
import * as THREE from 'three';
import { MapControls } from 'three/addons/controls/MapControls.js';

const $ = s => document.querySelector(s);
const esc = s => String(s).replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
let seed = (Math.random() * 2 ** 31) | 0;
const rnd = () => { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; };
const fmt = n => { n = Math.max(0, n); return n >= 1e6 ? (n / 1e6).toFixed(1) + 'M' : n >= 1e4 ? (n / 1e3).toFixed(0) + 'k' : n >= 1e3 ? (n / 1e3).toFixed(1) + 'k' : Math.floor(n) + ''; };
const money = n => '$' + fmt(n);
const hsl = (h, s, l) => { s /= 100; l /= 100; const k = n => (n + h / 30) % 12, a = s * Math.min(l, 1 - l), f = n => l - a * Math.max(-1, Math.min(k(n) - 3, 9 - k(n), 1)); return [f(0) * 255 | 0, f(8) * 255 | 0, f(4) * 255 | 0]; };
const css = c => `rgb(${c[0] | 0},${c[1] | 0},${c[2] | 0})`;
const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
const NAMES = ['Arvenia', 'Kaldor', 'Myrrh', 'Ostrava', 'Velmont', 'Tarsis', 'Zerath', 'Lunaris', 'Brakka', 'Corvel', 'Dunmar', 'Elyra', 'Faelgard', 'Gorund', 'Hespera', 'Istvar', 'Jorvik', 'Korsa', 'Lothar', 'Morvain', 'Nerith', 'Orsk', 'Pyrrhia', 'Quellon', 'Rhodan', 'Sylvar', 'Thalos', 'Umbria', 'Valka', 'Wendal'];
const PACTS = ['Iron Pact', 'Northern Accord', 'Sun Coalition', 'Free League', 'Crimson Union', 'Azure Concord', 'Stone Covenant', 'Silver Alliance'];
const PCOL = [['#e8c47a', [232, 196, 122]], ['#e5584b', [229, 88, 75]], ['#4aa3e0', [74, 163, 224]], ['#7ccf6b', [124, 207, 107]], ['#b98ae6', [185, 138, 230]], ['#f0913c', [240, 145, 60]], ['#f2f2f2', [242, 242, 242]]];

// ---------------- config ----------------
const cfg = { diff: 1, size: 1, bots: 9, win: 0.6, color: 0 };
const DIFF = [{ inc: .75, agg: .5, think: 1.4, eco: .8 }, { inc: 1, agg: .75, think: 1, eco: 1 }, { inc: 1.2, agg: 1, think: .75, eco: 1.25 }];

// ---------------- state ----------------
let W, H, N, owner, terr, shade, tileH, landTotal, defMul, protOwner, overlay;
let nat = [], atk = [], bld = [], bAt, missiles = [], alliances = [];
let rel, tie, warT, me = -1, state = 'menu', time = 0, cease = 25, speed = 1, paused = false;
let adj = [], cent = [], mode = null, sel = null, panel = null, lastPropose = 0;
const TIE = { DIP: 1, TRADE: 2, MIL: 4 };

// ---------------- map generation ----------------
function noise2() {
  const P = 256, g = new Float32Array(P * P); for (let i = 0; i < g.length; i++) g[i] = rnd();
  const sm = t => t * t * (3 - 2 * t);
  return (x, y) => { const xi = Math.floor(x), yi = Math.floor(y), xf = sm(x - xi), yf = sm(y - yi), a = g[(yi & 255) * P + (xi & 255)], b = g[(yi & 255) * P + ((xi + 1) & 255)], c = g[((yi + 1) & 255) * P + (xi & 255)], d = g[((yi + 1) & 255) * P + ((xi + 1) & 255)]; return a + (b - a) * xf + (c - a) * yf + (a - b - c + d) * xf * yf; };
}
function genMap() {
  const sz = [[200, 130], [270, 172], [350, 222]][cfg.size]; W = sz[0]; H = sz[1]; N = W * H;
  owner = new Int16Array(N); terr = new Uint8Array(N); shade = new Uint8Array(N); tileH = new Float32Array(N);
  defMul = new Float32Array(N).fill(1); protOwner = new Int16Array(N).fill(-9); overlay = new Uint8Array(N); bAt = new Int32Array(N).fill(-1);
  const n1 = noise2(), n2 = noise2(), h = new Float32Array(N);
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const nx = x / W, ny = y / H; let v = 0, a = 1, f = 3, t = 0;
    for (let o = 0; o < 5; o++) { v += n1(nx * f * W / H * 1.5 + o * 13, ny * f + o * 7) * a; t += a; a *= .5; f *= 2; } v /= t;
    const ex = Math.min(nx, 1 - nx) * 2, ey = Math.min(ny, 1 - ny) * 2, e = Math.min(1, Math.min(ex, ey) * 2.6);
    h[y * W + x] = v * .75 + e * .38 + (n2(nx * 18, ny * 12) - .5) * .05;
  }
  const s = [...h].sort((a, b) => a - b), sea = s[Math.floor(N * .4)], top = s[N - 1];
  for (let i = 0; i < N; i++) { owner[i] = h[i] > sea ? -1 : -2; shade[i] = clamp(((h[i] - sea) / (top - sea) * 255) | 0, 0, 255); if (owner[i] === -2) shade[i] = clamp(((sea - h[i]) * 900) | 0, 0, 255); }
  const comp = new Int32Array(N).fill(-1), q = new Int32Array(N); let best = -1, bestN = 0, cid = 0;
  for (let i = 0; i < N; i++) {
    if (owner[i] !== -1 || comp[i] >= 0) continue; let qh = 0, qt = 0, cnt = 0; q[qt++] = i; comp[i] = cid;
    while (qh < qt) { const k = q[qh++]; cnt++; const x = k % W; for (const j of [k - W, k + W, x > 0 ? k - 1 : -1, x < W - 1 ? k + 1 : -1]) if (j >= 0 && j < N && owner[j] === -1 && comp[j] < 0) { comp[j] = cid; q[qt++] = j; } }
    if (cnt > bestN) { bestN = cnt; best = cid; } cid++;
  }
  landTotal = 0; const n3 = noise2();
  for (let i = 0; i < N; i++) {
    if (owner[i] === -1 && comp[i] !== best) { owner[i] = -2; shade[i] = 10; }
    if (owner[i] === -1) { landTotal++; const x = i % W, y = (i / W) | 0; if (n3(x / W * 9, y / H * 6) > .66 && shade[i] > 60) terr[i] = 1; }
    tileH[i] = owner[i] === -2 ? -0.8 - shade[i] / 255 * 2.2 : 0.35 + Math.pow(shade[i] / 255, 1.25) * 7 + (terr[i] ? 1.6 : 0);
  }
  if (landTotal < N * .35) return genMap();
}

// ---------------- nations, diplomacy ----------------
function mkNation(name, col, isMe) { return { id: nat.length, name, col, troops: 150, money: 250, tiles: 0, alive: true, me: isMe, next: 2 + rnd() * 3, eco: 3 + rnd() * 3, dip: 4 + rnd() * 4, kills: 0, peak: 0, pers: rnd() * 30 - 15, mInc: 0, pInc: 0, pop: 0 }; }
const NN = () => nat.length;
const R = (a, b) => rel[a * NN() + b];
const addRel = (a, b, v) => { const n = NN(); const r = clamp(rel[a * n + b] + v, -100, 100); rel[a * n + b] = r; rel[b * n + a] = r; };
const hasTie = (a, b, t) => (tie[a * NN() + b] & t) !== 0;
const setTie = (a, b, t, on) => { const n = NN(); if (on) { tie[a * n + b] |= t; tie[b * n + a] |= t; } else { tie[a * n + b] &= ~t; tie[b * n + a] &= ~t; } };
const allyOf = a => alliances.find(x => x.members.includes(a));
const sameAlly = (a, b) => { const x = allyOf(a); return !!x && x.members.includes(b); };
const atWar = (a, b) => warT[a * NN() + b] > 0;
const canAttack = (a, b) => b < 0 || (!sameAlly(a, b) && !hasTie(a, b, TIE.MIL));
const tradeCount = a => { let c = 0; for (let j = 0; j < NN(); j++) if (j !== a && nat[j].alive && hasTie(a, j, TIE.TRADE)) c++; return c; };
function breakTies(a, b) { setTie(a, b, 7, false); }
function declareWar(a, b) {
  const n = NN(); breakTies(a, b); addRel(a, b, -45); warT[a * n + b] = warT[b * n + a] = 90;
  const A = allyOf(a), B = allyOf(b);
  if (B) for (const m of B.members) if (m !== b && m !== a) { addRel(m, a, -20); warT[m * n + a] = warT[a * n + m] = 60; if (hasTie(m, a, TIE.MIL)) setTie(m, a, TIE.MIL, false); }
  if (A) for (const m of A.members) if (m !== a && m !== b) { warT[m * n + b] = warT[b * n + m] = 60; }
  if (a === me || b === me) { const o = a === me ? b : a; note('⚔️', a === me ? `War with ${nat[o].name}` : `${nat[a].name} declared war!`, a === me ? 'All ties with them are broken.' : 'They broke all ties and are attacking you.', null, 7); }
}
function leaveAlliance(a) {
  const A = allyOf(a); if (!A) return; A.members = A.members.filter(m => m !== a);
  for (const m of A.members) addRel(a, m, -10);
  if (A.members.length < 2) { if (A.members.includes(me) && a !== me) note('⭐', `${A.name} dissolved`, 'Your alliance has no other members left.', null, 6); alliances = alliances.filter(x => x !== A); }
}
function joinAlliance(a, A) { if (A.members.length >= 5 || A.members.includes(a)) return false; leaveAlliance(a); A.members.push(a); for (const m of A.members) if (m !== a) { setTie(a, m, TIE.DIP | TIE.MIL, true); addRel(a, m, 10); } return true; }
function newAlliance(founder, other, name) {
  const used = alliances.map(x => x.name); name = name || PACTS.find(p => !used.includes(p)) || ('League ' + (alliances.length + 1));
  const A = { id: Date.now() + rnd(), name, members: [] }; alliances.push(A); joinAlliance(founder, A); if (other != null) joinAlliance(other, A); return A;
}
// AI evaluation of an offer from a to t
function accepts(t, a, kind) {
  const T = nat[t], A = nat[a]; let s = R(a, t) + T.pers * .5 + (A.troops > T.troops * 1.5 ? 8 : 0) - (atWar(t, a) ? 40 : 0);
  if (kind === 'dip') return s > -30;
  if (kind === 'trade') return hasTie(a, t, TIE.DIP) && s > 0;
  if (kind === 'mil') return hasTie(a, t, TIE.DIP) && s > 25;
  if (kind === 'ally') { const X = allyOf(a); if (X && X.members.length >= 5) return false; if (allyOf(t) && allyOf(t) !== X) return s > 75; if (X) { const avg = X.members.reduce((q, m) => q + R(m, t), 0) / X.members.length; s = Math.min(s, avg + 10); } return hasTie(a, t, TIE.MIL) && s > 40; }
  return false;
}

// ---------------- buildings ----------------
const POP_T = [0, 400, 1000, 2000, 3500, 5500, 8000, 11000, 15000, 20000];
const POP_CAP = 28000;
const cityLvl = p => { let l = 0; for (const t of POP_T) if (p >= t) l++; return clamp(l, 1, 10); };
const countB = (o, type) => bld.reduce((q, b) => q + (b.owner === o && b.type === type && !b.dead ? 1 : 0), 0);
const COST = {
  city: o => Math.round(220 * Math.pow(1.5, Math.max(0, countB(o, 'city') - 1))),
  fact: o => Math.round(260 * Math.pow(1.45, countB(o, 'fact'))),
  base: o => Math.round(450 * Math.pow(1.6, countB(o, 'base'))),
  factUp: l => Math.round(180 * Math.pow(1.5, l)),
  baseUp: l => Math.round(300 * Math.pow(1.5, l)),
  tank: l => Math.round(220 * Math.pow(1.45, l)), msl: l => Math.round(320 * Math.pow(1.45, l)), amd: l => Math.round(280 * Math.pow(1.45, l)),
  house: b => Math.round(80 + b.lvl * 70), strike: b => 90 + b.msl * 20,
};
const factInc = l => .9 * Math.pow(l, 1.2);
const cityTroop = l => .6 * Math.pow(l, 1.35);
const baseR = b => 6 + b.lvl * 1.4;
const baseDef = b => 1.25 + b.lvl * .1;
const amdR = b => 8 + b.amd * 2.5;
const amdP = b => Math.min(.95, .35 + b.amd * .06);
const mslR = b => 22 + b.msl * 5;
const mslBlast = b => 2 + b.msl * .35;
const mslCD = b => 30 - b.msl * 1.6;
const tx = i => i % W, ty = i => (i / W) | 0;
const dist = (i, j) => Math.hypot(tx(i) - tx(j), ty(i) - ty(j));
function canPlace(o, i) {
  if (i < 0 || owner[i] !== o) return false; const x = tx(i), y = ty(i);
  for (let dy = -3; dy <= 3; dy++) for (let dx = -3; dx <= 3; dx++) { const X = x + dx, Y = y + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; if (bAt[Y * W + X] >= 0) return false; }
  return true;
}
function place(o, type, i, free) {
  const n = nat[o], c = free ? 0 : COST[type](o); if (n.money < c || !canPlace(o, i)) return null;
  n.money -= c; const b = { id: bld.length, type, owner: o, tile: i, lvl: 1, pop: type === 'city' ? 300 : 0, tank: 0, msl: 0, amd: 0, cd: 0, capital: !!free };
  bld.push(b); bAt[i] = b.id; if (type === 'base') recomputeProt(); makeMesh(b); return b;
}
function destroyB(b) { b.dead = true; bAt[b.tile] = -1; removeMesh(b); if (b.type === 'base') recomputeProt(); if (sel && sel.b === b) closeSide(); }
function recomputeProt() {
  defMul.fill(1); protOwner.fill(-9);
  for (const b of bld) {
    if (b.dead || b.type !== 'base') continue; const r = baseR(b), x0 = tx(b.tile), y0 = ty(b.tile), m = baseDef(b);
    for (let dy = -Math.ceil(r); dy <= r; dy++) for (let dx = -Math.ceil(r); dx <= r; dx++) {
      if (dx * dx + dy * dy > r * r) continue; const X = x0 + dx, Y = y0 + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue;
      const i = Y * W + X; if (protOwner[i] === b.owner) defMul[i] = Math.max(defMul[i], m); else { protOwner[i] = b.owner; defMul[i] = m; }
    }
  }
}
const atkMul = o => 1 + Math.min(1, bld.reduce((q, b) => q + (!b.dead && b.owner === o && b.type === 'base' ? b.tank * .03 : 0), 0));
function captureB(b, o) {
  if (b.type === 'base') { destroyB(b); return; }
  b.owner = o; if (b.type === 'fact') b.lvl = Math.max(1, b.lvl - 1); else { b.pop *= .6; b.lvl = cityLvl(b.pop); b.capital = false; }
  makeMesh(b);
}

// ---------------- economy ----------------
function stats(n) {
  let cityT = 0, cityM = 0, maxB = 0, fact = 0, pop = n.tiles * 3, popInc = 0;
  for (const b of bld) {
    if (b.dead || b.owner !== n.id) continue;
    if (b.type === 'city') { cityT += cityTroop(b.lvl); cityM += .25 * b.lvl; maxB += 250 * b.lvl; pop += b.pop; popInc += cityGrow(b); }
    else if (b.type === 'fact') fact += factInc(b.lvl);
  }
  const tr = tradeCount(n.id), maxT = n.tiles * 12 + 150 + maxB;
  const k = Math.max(0, 1 - n.troops / maxT), mul = n.me ? 1 : DIFF[cfg.diff].inc;
  const troopInc = (n.tiles * .08 + n.troops * .01 + cityT) * k * mul;
  const moneyInc = (n.tiles * .01 + cityM + fact * (1 + .15 * tr) + tr * .4) * (n.me ? 1 : DIFF[cfg.diff].eco);
  return { maxT, troopInc, moneyInc, pop, popInc, trade: tr };
}
const cityGrow = b => (6 + b.pop * .01) * Math.max(0, 1 - b.pop / POP_CAP);

// ---------------- painting (ownership texture) ----------------
let texData, tex;
function landCol(i) {
  const s = shade[i] / 255;
  if (terr[i]) return [138 - s * 20, 124 - s * 18, 98 - s * 10];
  return [150 - s * 40, 168 - s * 36, 102 - s * 22];
}
function isBorder(i) { const o = owner[i], x = i % W; return (i >= W && owner[i - W] !== o) || (i < N - W && owner[i + W] !== o) || (x > 0 && owner[i - 1] !== o) || (x < W - 1 && owner[i + 1] !== o); }
function paint(i) {
  if (!texData) return; const o = owner[i], x = i % W, y = (i / W) | 0, p = ((H - 1 - y) * W + x) * 4; let c;
  if (o === -2) { const d = shade[i] / 255; c = [52 - d * 20, 120 - d * 40, 140 - d * 30]; }
  else if (o === -1) { c = landCol(i); if ((x + y) % 2 === 0) c = [c[0] - 4, c[1] - 4, c[2] - 4]; }
  else { const n = nat[o], b = isBorder(i), L = landCol(i); c = [n.col[0] * .78 + L[0] * .22, n.col[1] * .78 + L[1] * .22, n.col[2] * .78 + L[2] * .22]; if (b) c = [n.col[0] * .5, n.col[1] * .5, n.col[2] * .5]; }
  const ov = overlay[i] & 7, ed = overlay[i] & 8, f = ed ? .6 : .24;
  if (ov === 1) c = [c[0] * (1 - f) + 80 * f, c[1] * (1 - f) + 170 * f, c[2] * (1 - f) + 255 * f];
  else if (ov === 2) c = [c[0] * (1 - f) + 90 * f, c[1] * (1 - f) + 255 * f, c[2] * (1 - f) + 140 * f];
  else if (ov === 3) c = [c[0] * (1 - f) + 255 * f, c[1] * (1 - f) + 80 * f, c[2] * (1 - f) + 70 * f];
  else if (ov === 4) c = [c[0] * .4 + 255 * .6, c[1] * .4 + 255 * .6, c[2] * .4 + 255 * .6];
  else if (ov === 5) c = [c[0] * .4 + 255 * .6, c[1] * .4 + 60 * .6, c[2] * .4 + 60 * .6];
  texData[p] = c[0]; texData[p + 1] = c[1]; texData[p + 2] = c[2]; texData[p + 3] = 255;
}
let texDirty = true;
function paintAround(i) { paint(i); const x = i % W; if (i >= W) paint(i - W); if (i < N - W) paint(i + W); if (x > 0) paint(i - 1); if (x < W - 1) paint(i + 1); texDirty = true; }
function paintAll() { for (let i = 0; i < N; i++) paint(i); texDirty = true; }
function setOwner(i, o) {
  const p = owner[i]; if (p >= 0) nat[p].tiles--; owner[i] = o; if (o >= 0) nat[o].tiles++; paintAround(i);
  const bi = bAt[i]; if (bi >= 0 && o >= 0) captureB(bld[bi], o);
}
let ovList = [];
function setOverlay(list) { for (const i of ovList) { overlay[i] = 0; paint(i); } ovList = []; for (const [i, v] of list) { if ((overlay[i] & 8) && !(v & 8) && (overlay[i] & 7) === (v & 7)) continue; overlay[i] = v; ovList.push(i); paint(i); } texDirty = true; }
function circleTiles(c, r, v, out, onlyOwner) {
  const x0 = tx(c), y0 = ty(c);
  for (let dy = -Math.ceil(r); dy <= r; dy++) for (let dx = -Math.ceil(r); dx <= r; dx++) {
    const d2 = dx * dx + dy * dy; if (d2 > r * r) continue; const X = x0 + dx, Y = y0 + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue;
    const i = Y * W + X; if (owner[i] === -2) continue; if (onlyOwner != null && owner[i] !== onlyOwner) continue;
    const edge = d2 > (r - 1.1) * (r - 1.1); out.push([i, v >= 4 ? v : v | (edge ? 8 : 0)]);
  }
}
function refreshOverlay() {
  const L = [];
  if (sel && sel.b && !sel.b.dead && sel.b.type === 'base') { const b = sel.b; circleTiles(b.tile, baseR(b), 1, L); if (b.amd) circleTiles(b.tile, amdR(b), 2, L); if (b.msl && b.owner === me) circleTiles(b.tile, mslR(b), 3, L); }
  if (mode === 'missile') for (const b of bld) if (!b.dead && b.owner === me && b.type === 'base' && b.msl) circleTiles(b.tile, mslR(b), 3, L);
  if (hoverTile >= 0 && (mode === 'city' || mode === 'fact' || mode === 'base')) { const ok = canPlace(me, hoverTile); const r = mode === 'base' ? 0 : 1.6; if (mode === 'base' && ok) circleTiles(hoverTile, 6 + 1.4, 1, L); circleTiles(hoverTile, 1.8, ok ? 4 : 5, L); }
  if (hoverTile >= 0 && mode === 'missile') { const src = missileSource(hoverTile); if (src) circleTiles(hoverTile, mslBlast(src), 5, L); }
  setOverlay(L);
}

// ---------------- attacks ----------------
function launch(a, t, amount) {
  const A = nat[a]; amount = Math.min(amount, A.troops); if (amount < 1 || !A.alive) return false;
  if (t >= 0 && time < cease) return false;
  if (t >= 0 && !canAttack(a, t)) return false;
  if (t >= 0 && (hasTie(a, t, TIE.DIP) || hasTie(a, t, TIE.TRADE) || !atWar(a, t))) declareWar(a, t);
  if (t >= 0) {
    warT[a * NN() + t] = warT[t * NN() + a] = Math.max(warT[a * NN() + t], 60);
    const rv = atk.find(x => x.a === t && x.t === a && !x.dead);
    if (rv) { const m = Math.min(rv.b, amount); rv.b -= m; amount -= m; A.troops -= m; if (rv.b <= 0) endAtk(rv, false); if (amount < 1) return true; }
    callToArms(t, a);
  }
  A.troops -= amount; const ex = atk.find(x => x.a === a && x.t === t && !x.dead); if (ex) ex.b += amount; else atk.push({ a, t, b: amount, c: [], p: [] }); return true;
}
function endAtk(x, refund = true) { if (refund && nat[x.a].alive) nat[x.a].troops += x.b; x.b = 0; x.dead = true; }
function callToArms(victim, aggressor) {
  const helpers = new Set(); const A = allyOf(victim); if (A) A.members.forEach(m => helpers.add(m));
  for (let j = 0; j < NN(); j++) if (hasTie(victim, j, TIE.MIL)) helpers.add(j);
  helpers.delete(victim); helpers.delete(aggressor);
  for (const h of helpers) {
    const H_ = nat[h]; if (!H_.alive || H_.me || !canAttack(h, aggressor) || time < cease) continue;
    if (!(adj[h] && adj[h][aggressor])) continue; if (atk.some(x => x.a === h && x.t === aggressor && !x.dead)) continue;
    const st = stats(H_); if (H_.troops < st.maxT * .25) continue;
    warT[h * NN() + aggressor] = warT[aggressor * NN() + h] = 60;
    if (hasTie(h, aggressor, 7)) breakTies(h, aggressor); addRel(h, aggressor, -15);
    H_.troops -= 0; atk.push({ a: h, t: aggressor, b: H_.troops * .35, c: [], p: [] }); H_.troops *= .65;
    if (victim === me) note('🤝', `${H_.name} joins the fight`, `Your ally attacks ${nat[aggressor].name}.`, null, 6);
  }
}
function kill(T, A) {
  T.alive = false; T.troops = 0; atk.forEach(x => { if (x.a === T.id || x.t === T.id) endAtk(x, x.a !== T.id); });
  leaveAlliance(T.id); A.kills++;
  for (const b of bld) if (!b.dead && b.owner === T.id) { if (b.type === 'base') destroyB(b); }
  if (T.me) over(false, `${A.name} conquered your last territory.`); else note('💀', `${T.name} has fallen`, `Conquered by ${A.name}.`, null, 6);
}

// ---------------- missiles ----------------
function missileSource(target) {
  let best = null, bd = 1e9;
  for (const b of bld) { if (b.dead || b.owner !== me || b.type !== 'base' || !b.msl || b.cd > 0) continue; const d = dist(b.tile, target); if (d <= mslR(b) && d < bd) { bd = d; best = b; } }
  return best;
}
function fireMissile(src, target) {
  const o = src.owner, n = nat[o], T = owner[target]; if (T < 0 || T === o || time < cease) return false;
  if (!canAttack(o, T)) return false; const c = COST.strike(src); if (n.money < c || src.cd > 0) return false;
  if (!atWar(o, T)) declareWar(o, T); n.money -= c; src.cd = mslCD(src);
  let icp = null; // interception by target's (or its allies') AMD
  const defenders = new Set([T]); const A = allyOf(T); if (A) A.members.forEach(m => defenders.add(m));
  for (const b of bld) { if (b.dead || b.type !== 'base' || !b.amd || !defenders.has(b.owner)) continue; if (dist(b.tile, target) <= amdR(b) && rnd() < amdP(b)) { icp = b; break; } }
  missiles.push({ src, from: src.tile, to: target, t: 0, dur: 2.2 + dist(src.tile, target) / 30, owner: o, target: T, lvl: src.msl, icp, done: false });
  makeMissileMesh(missiles[missiles.length - 1]);
  return true;
}
function impact(m) {
  const T = nat[m.target], r = 2 + m.lvl * .35; if (!T || !T.alive) return;
  let hit = 0; const x0 = tx(m.to), y0 = ty(m.to);
  for (let dy = -Math.ceil(r); dy <= r; dy++) for (let dx = -Math.ceil(r); dx <= r; dx++) { if (dx * dx + dy * dy > r * r) continue; const X = x0 + dx, Y = y0 + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const i = Y * W + X; if (owner[i] === T.id) hit++; const bi = bAt[i]; if (bi >= 0) damageB(bld[bi], m); }
  const dens = T.troops / Math.max(1, T.tiles), loss = 25 + m.lvl * 60 + hit * dens * .6;
  T.troops = Math.max(0, T.troops - loss);
  if (m.target === me) note('💥', 'Missile strike!', `${nat[m.owner].name} hit you: −${fmt(loss)} troops.`, null, 5);
  if (m.owner === me) note('🎯', 'Strike confirmed', `${T.name} lost ${fmt(loss)} troops.`, null, 4);
}
function damageB(b, m) {
  if (b.dead || b.owner === m.owner) return;
  if (b.type === 'city') { b.pop *= .7; b.lvl = cityLvl(b.pop); }
  else if (b.type === 'fact') b.lvl = Math.max(1, b.lvl - 1);
  else { if (b.tank) b.tank--; else if (b.msl) b.msl--; else if (b.amd) b.amd--; else if (b.lvl > 1) b.lvl--; else return destroyB(b); recomputeProt(); }
  makeMesh(b);
}

// ---------------- simulation ----------------
function tick(dt) {
  time += dt; const n = NN();
  for (let k = 0; k < warT.length; k++) if (warT[k] > 0) warT[k] -= dt;
  for (const N_ of nat) {
    if (!N_.alive) continue; const st = stats(N_);
    N_.troops = Math.min(st.maxT, N_.troops + st.troopInc * dt); N_.money += st.moneyInc * dt; N_.mInc = st.moneyInc; N_.pInc = st.popInc; N_.pop = st.pop; N_.peak = Math.max(N_.peak, N_.tiles);
  }
  for (const b of bld) {
    if (b.dead) continue;
    if (b.type === 'city') { const pl = b.lvl; b.pop = Math.min(POP_CAP, b.pop + cityGrow(b) * dt); b.lvl = cityLvl(b.pop); if (b.lvl !== pl) { makeMesh(b); if (b.owner === me) note('🏙️', `City grew to level ${b.lvl}`, `More troops and a higher army limit.`, null, 4); } }
    if (b.cd > 0) b.cd -= dt;
  }
  // missiles in flight
  for (const m of missiles) { if (m.done) continue; m.t += dt; if (m.icp && m.t >= m.dur * .62) { m.done = true; boom(m, true); if (m.target === me) note('🛡️', 'Missile intercepted', 'Your air defence shot it down.', null, 4); else if (m.owner === me) note('🛡️', 'Missile intercepted', `${nat[m.target].name}'s air defence stopped it.`, null, 4); } else if (m.t >= m.dur) { m.done = true; impact(m); boom(m, false); } }
  missiles = missiles.filter(m => !m.done || m.fx);
  // attacks
  atk = atk.filter(x => !x.dead);
  if (atk.length) {
    const map = new Map(); for (const x of atk) { x.c.length = 0; x.p = x.p || []; x.p.length = 0; x.last = -1; map.set(x.a * 64 + (x.t + 1), x); }
    for (let i = 0; i < N; i++) {
      const o = owner[i]; if (o === -2) continue; const x = i % W;
      const ch = j => { const oj = owner[j]; if (oj >= 0 && oj !== o) { const A = map.get(oj * 64 + (o + 1)); if (A && A.last !== i) { A.last = i; let k2 = 0; if (i >= W && owner[i - W] === oj) k2++; if (i < N - W && owner[i + W] === oj) k2++; if (x > 0 && owner[i - 1] === oj) k2++; if (x < W - 1 && owner[i + 1] === oj) k2++; if (k2 >= 3) A.p.push(i); else A.c.push(i); } } };
      if (i >= W) ch(i - W); if (i < N - W) ch(i + W); if (x > 0) ch(i - 1); if (x < W - 1) ch(i + 1);
    }
    for (const x of atk) {
      if (x.dead) continue; const A = nat[x.a], T = x.t >= 0 ? nat[x.t] : null;
      if (!A.alive || (T && !T.alive) || (!x.c.length && !x.p.length)) { endAtk(x); continue; }
      const k = Math.max(1, Math.ceil((x.c.length + x.p.length) * .22 * dt * 10)), am = atkMul(x.a);
      const c = x.p.concat(x.c), np = x.p.length;
      for (let j = 0; j < k && j < c.length; j++) {
        if (j >= np) { const r = j + ((rnd() * (c.length - j)) | 0); const tmp = c[j]; c[j] = c[r]; c[r] = tmp; } const i = c[j];
        if (owner[i] !== x.t) continue; const tm = terr[i] ? 1.7 : 1;
        let cost; if (!T) cost = 1.1 * tm / am; else { const dens = T.troops / Math.max(1, T.tiles), dm = protOwner[i] === T.id ? defMul[i] : 1; cost = (1.6 + dens * 1.15) * tm * dm / am; }
        if (x.b < cost) { endAtk(x); break; }
        x.b -= cost; if (T) { const dens = T.troops / Math.max(1, T.tiles); T.troops = Math.max(0, T.troops - dens * .85); }
        setOwner(i, x.a); if (T && T.tiles <= 0) { kill(T, A); break; }
      }
      if (x.b < 1) endAtk(x);
    }
  }
  // AI
  for (const B of nat) {
    if (!B.alive || B.me) continue;
    B.next -= dt; if (B.next <= 0) { B.next = (1.2 + rnd() * 2.2) * DIFF[cfg.diff].think; thinkWar(B); }
    B.eco -= dt; if (B.eco <= 0) { B.eco = 2.5 + rnd() * 2.5; thinkEco(B); }
    B.dip -= dt; if (B.dip <= 0) { B.dip = 4 + rnd() * 4; thinkDip(B); }
  }
}
function thinkWar(B) {
  const st = stats(B), m = st.maxT, ag = DIFF[cfg.diff].agg, nb = adj[B.id] || {}, ready = B.troops / m;
  if (nb[-1] && B.troops > 30 && ready > .12) { launch(B.id, -1, B.troops * (.35 + rnd() * .3)); return; }
  if (time < cease) return;
  // missiles
  for (const b of bld) {
    if (b.dead || b.owner !== B.id || b.type !== 'base' || !b.msl || b.cd > 0 || B.money < COST.strike(b) * 1.5) continue;
    let tgt = -1, bs = -1e9;
    for (const c of bld) { if (c.dead || c.owner === B.id || !canAttack(B.id, c.owner) || !(atWar(B.id, c.owner) || R(B.id, c.owner) < -30)) continue; const d = dist(b.tile, c.tile); if (d > mslR(b)) continue; const s = (c.type === 'base' ? 3 : c.type === 'city' ? 2 : 1) * c.lvl - d * .02; if (s > bs) { bs = s; tgt = c.tile; } }
    if (tgt >= 0 && rnd() < .5 * ag + .2) fireMissile(b, tgt);
  }
  if (ready < .6 - ag * .25) return;
  let best = null, bs = -1e9;
  for (const k in nb) {
    const t = +k; if (t < 0) continue; const T = nat[t]; if (!T || !T.alive || !canAttack(B.id, t)) continue;
    const r = R(B.id, t); if (r > 25 && !atWar(B.id, t)) continue; if (hasTie(B.id, t, TIE.DIP) && r > -15 && !atWar(B.id, t)) continue;
    const dens = T.troops / Math.max(1, T.tiles), my = B.troops / Math.max(1, B.tiles);
    let s = (my - dens) * 2 + nb[k] * .05 - T.troops / (B.troops + 1) * 3 - r * .05 + (atWar(B.id, t) ? 6 : 0) + (T.me ? ag * 1.2 : 0) + rnd() * 2;
    if (s > bs) { bs = s; best = t; }
  }
  if (best === null) return; const T = nat[best], ratio = B.troops / (T.troops + 1);
  if (ratio < .7 - ag * .25 && ready < .92 && !atWar(B.id, best)) return;
  launch(B.id, best, B.troops * (.45 + ag * .3 + rnd() * .15));
}
function randomOwnTile(o, pred) { for (let k = 0; k < 120; k++) { const i = (rnd() * N) | 0; if (owner[i] === o && (!pred || pred(i))) return i; } return -1; }
function thinkEco(B) {
  const o = B.id, cities = countB(o, 'city'), facts = countB(o, 'fact'), bases = countB(o, 'base');
  const want = [];
  if (cities < 1 + B.tiles / 700) want.push(['city']);
  if (facts < Math.max(1, cities)) want.push(['fact']);
  if (time > cease && bases < Math.floor(B.tiles / 1600) + (B.tiles > 500 ? 1 : 0)) want.push(['base']);
  for (const [t] of want) { if (B.money >= COST[t](o)) { const i = randomOwnTile(o, j => canPlace(o, j) && !isBorder(j)); if (i >= 0) { place(o, t, i); return; } } }
  // upgrades
  const mine = bld.filter(b => !b.dead && b.owner === o && b.type !== 'city');
  if (!mine.length) return; const b = mine[(rnd() * mine.length) | 0];
  if (b.type === 'fact' && b.lvl < 10 && B.money > COST.factUp(b.lvl) * 1.2) { B.money -= COST.factUp(b.lvl); b.lvl++; makeMesh(b); return; }
  if (b.type === 'base') {
    const opts = []; if (b.lvl < 10) opts.push(['lvl', COST.baseUp(b.lvl)]); if (b.tank < b.lvl) opts.push(['tank', COST.tank(b.tank)]); if (b.msl < b.lvl && cfg.diff > 0) opts.push(['msl', COST.msl(b.msl)]); if (b.amd < b.lvl) opts.push(['amd', COST.amd(b.amd)]);
    const op = opts[(rnd() * opts.length) | 0]; if (op && B.money > op[1] * 1.15) { B.money -= op[1]; b[op[0]]++; recomputeProt(); makeMesh(b); }
  }
}
function thinkDip(B) {
  const o = B.id, n = NN();
  for (let j = 0; j < n; j++) {
    if (j === o || !nat[j].alive) continue; const r = R(o, j);
    if (atWar(o, j)) continue;
    if (nat[j].me) {
      if (time - lastPropose < 35 || document.querySelectorAll('.nt .bt').length || rnd() > .35) continue;
      let kind = null; if (!hasTie(o, j, TIE.DIP) && r > -5) kind = 'dip'; else if (hasTie(o, j, TIE.DIP) && !hasTie(o, j, TIE.TRADE) && r > 15) kind = 'trade'; else if (hasTie(o, j, TIE.TRADE) && !hasTie(o, j, TIE.MIL) && r > 40) kind = 'mil'; else if (hasTie(o, j, TIE.MIL) && !sameAlly(o, j) && r > 55 && !(allyOf(me) && allyOf(me).members.length >= 5) && !(allyOf(o) && allyOf(o).members.length >= 5)) kind = 'ally';
      if (kind) { lastPropose = time; propose(o, kind); }
      continue;
    }
    if (!hasTie(o, j, TIE.DIP) && r > -10 && rnd() < .3) { setTie(o, j, TIE.DIP, true); continue; }
    if (hasTie(o, j, TIE.DIP) && !hasTie(o, j, TIE.TRADE) && r > 10 && rnd() < .3) { setTie(o, j, TIE.TRADE, true); continue; }
    if (hasTie(o, j, TIE.TRADE) && !hasTie(o, j, TIE.MIL) && r > 35 && rnd() < .25) { setTie(o, j, TIE.MIL, true); continue; }
    if (hasTie(o, j, TIE.MIL) && r > 52 && !sameAlly(o, j) && rnd() < .2) {
      const A = allyOf(o), Bj = allyOf(j);
      if (!A && !Bj) { const X = newAlliance(o, j); if (allyOf(me) == null || true) note('⭐', `${X.name} formed`, `${nat[o].name} and ${nat[j].name} became allies.`, null, 5); }
      else if (A && !Bj && A.members.length < 5 && !A.members.includes(me)) joinAlliance(j, A);
      else if (!A && Bj && Bj.members.length < 5 && !Bj.members.includes(me)) joinAlliance(o, Bj);
    }
    if (r < -25 && hasTie(o, j, TIE.TRADE | TIE.MIL)) { setTie(o, j, TIE.TRADE | TIE.MIL, false); }
  }
  const A = allyOf(o); if (A) { const avg = A.members.filter(m => m !== o).reduce((q, m) => q + R(o, m), 0) / Math.max(1, A.members.length - 1); if (avg < 5) leaveAlliance(o); }
}
const KIND = { dip: 'an embassy (diplomatic ties)', trade: 'a trade agreement', mil: 'a military pact', ally: 'an alliance' };
function propose(from, kind) {
  const F = nat[from];
  note('📜', `${F.name} proposes ${kind === 'ally' ? 'an alliance' : kind === 'dip' ? 'diplomatic ties' : kind === 'trade' ? 'a trade deal' : 'a military pact'}`, `Relations: ${R(from, me) | 0}`, [['Accept', () => acceptOffer(from, kind)], ['Decline', () => addRel(from, me, -4)]], 18);
  $('#dD').classList.remove('hide');
}
function acceptOffer(from, kind) {
  if (!nat[from].alive) return;
  if (kind === 'dip') setTie(from, me, TIE.DIP, true); else if (kind === 'trade') setTie(from, me, TIE.DIP | TIE.TRADE, true); else if (kind === 'mil') setTie(from, me, TIE.DIP | TIE.MIL, true);
  else if (kind === 'ally') { const A = allyOf(me) || allyOf(from); if (A) { if (A.members.length >= 5) return note('⭐', 'Alliance is full', 'Max 5 members.', null, 4); joinAlliance(A.members.includes(me) ? from : me, A); } else newAlliance(me, from); }
  addRel(from, me, 6); note('✅', 'Agreement signed', `${KIND[kind]} with ${nat[from].name}.`, null, 4); refreshPanel();
}
// relations drift & adjacency (1/s)
function scan() {
  const n = NN(); adj = nat.map(() => ({})); const sx = new Float64Array(n), sy = new Float64Array(n), ct = new Int32Array(n);
  for (let i = 0; i < N; i++) {
    const o = owner[i]; if (o === -2) continue; const x = i % W, y = (i / W) | 0;
    if (o >= 0) { sx[o] += x; sy[o] += y; ct[o]++; }
    const r = x < W - 1 ? owner[i + 1] : -2, d = i < N - W ? owner[i + W] : -2;
    for (const q of [r, d]) { if (q === -2 || q === o) continue; if (o >= 0) adj[o][q] = (adj[o][q] || 0) + 1; if (q >= 0) adj[q][o] = (adj[q][o] || 0) + 1; }
  }
  cent = nat.map((N_, k) => ct[k] ? { x: sx[k] / ct[k], y: sy[k] / ct[k] } : null);
  cent.forEach((c, k) => { if (!c) return; const i = Math.round(c.y) * W + Math.round(c.x); if (owner[i] !== k) { let bd = 1e9, bi = -1; for (let j = 0; j < N; j += 3) if (owner[j] === k) { const dx = j % W - c.x, dy = ((j / W) | 0) - c.y, d2 = dx * dx + dy * dy; if (d2 < bd) { bd = d2; bi = j; } } if (bi >= 0) { c.x = bi % W; c.y = (bi / W) | 0; } } });
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) {
    if (!nat[a].alive || !nat[b].alive) continue; let d = 0; const t = tie[a * n + b];
    if (adj[a][b]) d -= .05; if (t & 1) d += .12; if (t & 2) d += .15; if (t & 4) d += .15; if (sameAlly(a, b)) d += .2; if (atWar(a, b)) d -= .3;
    d -= R(a, b) * .002; addRel(a, b, d);
  }
}

// ---------------- three.js ----------------
let renderer, scene, camera, controls, terrain, water, sun, raycaster = new THREE.Raycaster(), meshes = new Map(), mGroup, fxGroup;
const MAT = {}; const GEO = {};
function initGL() {
  renderer = new THREE.WebGLRenderer({ canvas: $('#gl'), antialias: true, powerPreference: 'high-performance' });
  renderer.setPixelRatio(Math.min(2, devicePixelRatio || 1)); renderer.setSize(innerWidth, innerHeight);
  renderer.shadowMap.enabled = true; renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  renderer.toneMapping = THREE.ACESFilmicToneMapping; renderer.toneMappingExposure = 1.05;
  scene = new THREE.Scene(); scene.background = new THREE.Color(0x9fc4cf); scene.fog = new THREE.Fog(0x9fc4cf, 260, 620);
  camera = new THREE.PerspectiveCamera(40, innerWidth / innerHeight, 1, 2000);
  controls = new MapControls(camera, renderer.domElement); controls.enableDamping = true; controls.dampingFactor = .12; controls.screenSpacePanning = false;
  controls.maxPolarAngle = 1.18; controls.minDistance = 18; controls.zoomSpeed = 1.2;
  scene.add(new THREE.HemisphereLight(0xdff1ff, 0x4a5a3a, 1.15));
  sun = new THREE.DirectionalLight(0xfff1d6, 2.1); sun.position.set(-120, 200, 90); sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.bias = -.0006; scene.add(sun); scene.add(sun.target);
  mGroup = new THREE.Group(); scene.add(mGroup); fxGroup = new THREE.Group(); scene.add(fxGroup);
  GEO.box = new THREE.BoxGeometry(1, 1, 1); GEO.cyl = new THREE.CylinderGeometry(.5, .5, 1, 10); GEO.hex = new THREE.CylinderGeometry(1, 1, 1, 6); GEO.cone = new THREE.ConeGeometry(.5, 1, 8); GEO.sph = new THREE.SphereGeometry(.5, 12, 8); GEO.dish = new THREE.SphereGeometry(.5, 12, 6, 0, Math.PI * 2, 0, Math.PI / 2.4);
  MAT.wall = new THREE.MeshStandardMaterial({ color: 0xece4d2, roughness: .85 }); MAT.dark = new THREE.MeshStandardMaterial({ color: 0x59605c, roughness: .8 }); MAT.metal = new THREE.MeshStandardMaterial({ color: 0x9aa3a7, roughness: .45, metalness: .5 });
  MAT.pad = new THREE.MeshStandardMaterial({ color: 0x6e775e, roughness: .95 }); MAT.olive = new THREE.MeshStandardMaterial({ color: 0x5b6a3a, roughness: .8 }); MAT.glass = new THREE.MeshStandardMaterial({ color: 0xbfe6ff, roughness: .2, metalness: .2, emissive: 0x223344 });
  MAT.missile = new THREE.MeshStandardMaterial({ color: 0xffffff, emissive: 0xff5533, emissiveIntensity: 1.4 }); MAT.boom = new THREE.MeshBasicMaterial({ color: 0xffb347, transparent: true, opacity: .9 }); MAT.icp = new THREE.MeshBasicMaterial({ color: 0x9fe8ff, transparent: true, opacity: .9 });
  addEventListener('resize', () => { renderer.setSize(innerWidth, innerHeight); camera.aspect = innerWidth / innerHeight; camera.updateProjectionMatrix(); });
}
const vH = (vx, vy) => { let s = 0, c = 0; for (let dy = -1; dy <= 0; dy++) for (let dx = -1; dx <= 0; dx++) { const X = vx + dx, Y = vy + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) { s += -2; c++; continue; } s += tileH[Y * W + X]; c++; } return s / c; };
let vGrid;
const topH = i => { const x = tx(i), y = ty(i), w = W + 1; return (vGrid[y * w + x] + vGrid[y * w + x + 1] + vGrid[(y + 1) * w + x] + vGrid[(y + 1) * w + x + 1]) / 4; };
const wpos = i => new THREE.Vector3(tx(i) - W / 2 + .5, Math.max(0, topH(i)), ty(i) - H / 2 + .5);
function buildTerrain() {
  if (terrain) { scene.remove(terrain); terrain.geometry.dispose(); }
  if (water) { scene.remove(water); water.geometry.dispose(); }
  const geo = new THREE.PlaneGeometry(W, H, W, H); geo.rotateX(-Math.PI / 2);
  const pos = geo.attributes.position; vGrid = new Float32Array((W + 1) * (H + 1));
  for (let vy = 0; vy <= H; vy++) for (let vx = 0; vx <= W; vx++) { const h = vH(vx, vy); vGrid[vy * (W + 1) + vx] = h; pos.setY(vy * (W + 1) + vx, h); }
  geo.computeVertexNormals();
  texData = new Uint8Array(W * H * 4); tex = new THREE.DataTexture(texData, W, H, THREE.RGBAFormat); tex.magFilter = THREE.NearestFilter; tex.minFilter = THREE.LinearFilter; tex.colorSpace = THREE.SRGBColorSpace; tex.generateMipmaps = false;
  paintAll(); tex.needsUpdate = true;
  terrain = new THREE.Mesh(geo, new THREE.MeshStandardMaterial({ map: tex, roughness: .95, flatShading: true })); terrain.receiveShadow = true; terrain.castShadow = true; scene.add(terrain);
  const wg = new THREE.PlaneGeometry(W * 3, H * 3, 1, 1); wg.rotateX(-Math.PI / 2);
  water = new THREE.Mesh(wg, new THREE.MeshStandardMaterial({ color: 0x3f8fa6, roughness: .25, metalness: .15, transparent: true, opacity: .82 })); water.position.y = .02; water.receiveShadow = true; scene.add(water);
  const S = Math.max(W, H); sun.shadow.camera.left = -S * .6; sun.shadow.camera.right = S * .6; sun.shadow.camera.top = S * .6; sun.shadow.camera.bottom = -S * .6; sun.shadow.camera.far = 600; sun.shadow.camera.updateProjectionMatrix();
  controls.maxDistance = S * 1.25; scene.fog.near = S * 1.1; scene.fog.far = S * 2.6;
  for (const m of meshes.values()) mGroup.remove(m); meshes.clear();
}
function camTo(x, z, d) { controls.target.set(x, 0, z); camera.position.set(x, d * .8, z + d * .62); controls.update(); }
const natMat = o => { const k = 'n' + o; if (!MAT[k]) MAT[k] = new THREE.MeshStandardMaterial({ color: new THREE.Color(css(nat[o].col)), roughness: .7 }); return MAT[k]; };
function part(geo, mat, sx, sy, sz, x, y, z) { const m = new THREE.Mesh(geo, mat); m.scale.set(sx, sy, sz); m.position.set(x, y + sy / 2, z); m.castShadow = true; m.receiveShadow = true; return m; }
function makeMesh(b) {
  removeMesh(b); if (b.dead || !scene) return; const g = new THREE.Group(), nm = natMat(b.owner), p = wpos(b.tile); g.position.copy(p);
  if (b.type === 'city') {
    g.add(part(GEO.hex, MAT.pad, 2.1, .3, 2.1, 0, -.15, 0));
    const n = Math.min(9, 1 + b.lvl), r = seedFrom(b.id);
    for (let k = 0; k < n; k++) { const a = k / n * Math.PI * 2 + r * 6, rr = k === 0 ? 0 : .55 + (k % 3) * .35, h = .5 + (k === 0 ? b.lvl * .32 : (b.lvl * .14) * ((k * 37 % 10) / 10 + .4)); const x = Math.cos(a) * rr, z = Math.sin(a) * rr, s = k === 0 ? .7 : .42;
      g.add(part(GEO.box, k % 2 ? MAT.wall : MAT.glass, s, h, s, x, .15, z)); g.add(part(GEO.box, nm, s * 1.05, .12, s * 1.05, x, .15 + h, z)); }
    if (b.capital) { g.add(part(GEO.cyl, MAT.metal, .06, 1.8, .06, .9, .15, -.9)); g.add(part(GEO.box, nm, .6, .38, .04, 1.2, 1.55, -.9)); }
  } else if (b.type === 'fact') {
    g.add(part(GEO.box, MAT.pad, 2.2, .25, 1.7, 0, -.1, 0));
    g.add(part(GEO.box, MAT.wall, 1.7, .7, 1.1, -.1, .15, 0)); g.add(part(GEO.box, nm, 1.8, .16, 1.2, -.1, .85, 0));
    const ch = 1 + Math.floor(b.lvl / 3.4); for (let k = 0; k < ch; k++) g.add(part(GEO.cyl, MAT.dark, .22, .9 + b.lvl * .08, .22, .45 - k * .45, .15, -.45));
    if (b.lvl >= 5) g.add(part(GEO.box, MAT.wall, .7, .5, .6, .75, .15, .5));
  } else {
    g.add(part(GEO.hex, MAT.pad, 1.9, .3, 1.9, 0, -.15, 0)); g.add(part(GEO.hex, MAT.olive, 1.4, .18, 1.4, 0, .15, 0));
    g.add(part(GEO.box, MAT.olive, .8, .45 + b.lvl * .04, .6, -.5, .33, .35)); g.add(part(GEO.cyl, MAT.metal, .05, 1.6, .05, .7, .33, .7)); g.add(part(GEO.box, nm, .5, .32, .03, .95, 1.6, .7));
    if (b.tank) { g.add(part(GEO.box, MAT.olive, .55, .2, .35, .55, .33, -.35)); g.add(part(GEO.box, MAT.olive, .28, .14, .24, .5, .53, -.35)); g.add(part(GEO.box, MAT.dark, .4, .05, .05, .8, .58, -.35)); }
    if (b.msl) { g.add(part(GEO.cyl, MAT.metal, .26, .9 + b.msl * .05, .26, -.55, .33, -.4)); g.add(part(GEO.cone, nm, .26, .3, .26, -.55, 1.23 + b.msl * .05, -.4)); }
    if (b.amd) { g.add(part(GEO.cyl, MAT.dark, .12, .5, .12, .1, .33, -.65)); const d = part(GEO.dish, MAT.metal, .8, .5, .8, .1, .75, -.65); d.rotation.x = -.6; g.add(d); }
  }
  const s = 1.75; g.scale.setScalar(s); mGroup.add(g); meshes.set(b.id, g);
}
const seedFrom = k => ((k * 9301 + 49297) % 233280) / 233280;
function removeMesh(b) { const m = meshes.get(b.id); if (m) { mGroup.remove(m); meshes.delete(b.id); } }
function makeMissileMesh(m) {
  const g = new THREE.Group(); const body = new THREE.Mesh(GEO.cone, MAT.missile); body.scale.set(.5, 1.4, .5); body.rotation.x = Math.PI / 2; g.add(body);
  const glow = new THREE.Mesh(GEO.sph, new THREE.MeshBasicMaterial({ color: 0xff9955, transparent: true, opacity: .6 })); glow.scale.setScalar(1.1); g.add(glow);
  m.mesh = g; fxGroup.add(g);
  const pts = []; m.p0 = wpos(m.from); m.p0.y += 2; m.p1 = wpos(m.to); const dd = m.p0.distanceTo(m.p1); m.apex = 8 + dd * .35;
  if (m.icp) { m.ip = wpos(m.icp.tile); m.ip.y += 2; }
}
function mPos(m, t) { const p = new THREE.Vector3().lerpVectors(m.p0, m.p1, t); p.y += Math.sin(t * Math.PI) * m.apex; return p; }
function boom(m, intercepted) {
  if (m.mesh) fxGroup.remove(m.mesh);
  const p = intercepted ? mPos(m, m.t / m.dur) : m.p1.clone(); const s = new THREE.Mesh(GEO.sph, (intercepted ? MAT.icp : MAT.boom).clone()); s.position.copy(p); fxGroup.add(s);
  m.fx = { mesh: s, t: 0, max: intercepted ? 4 : 3 + m.lvl * .8 };
}
function updateFX(dt) {
  for (const m of missiles) {
    if (!m.done && m.mesh) { const t = m.t / m.dur, p = mPos(m, t), q = mPos(m, Math.min(1, t + .02)); m.mesh.position.copy(p); m.mesh.lookAt(q); }
    if (m.fx) { m.fx.t += dt; const k = m.fx.t / .8; m.fx.mesh.scale.setScalar(1 + k * m.fx.max * 2); m.fx.mesh.material.opacity = Math.max(0, .9 * (1 - k)); if (k >= 1) { fxGroup.remove(m.fx.mesh); m.fx.mesh.material.dispose(); m.fx = null; } }
  }
}
// ray → tile (iterative height refinement)
function pickTile(cx, cy) {
  if (!W) return -1; const v = new THREE.Vector2(cx / innerWidth * 2 - 1, -(cy / innerHeight) * 2 + 1); raycaster.setFromCamera(v, camera);
  const o = raycaster.ray.origin, d = raycaster.ray.direction; if (d.y >= 0) return -1; let h = 1, x = 0, z = 0;
  for (let k = 0; k < 4; k++) { const t = (h - o.y) / d.y; x = o.x + d.x * t; z = o.z + d.z * t; const X = Math.floor(x + W / 2), Y = Math.floor(z + H / 2); if (X < 0 || Y < 0 || X >= W || Y >= H) return -1; h = Math.max(0, topH(Y * W + X)); }
  const X = Math.floor(x + W / 2), Y = Math.floor(z + H / 2); return X >= 0 && Y >= 0 && X < W && Y < H ? Y * W + X : -1;
}
function project(v) { const p = v.clone().project(camera); return { x: (p.x + 1) / 2 * innerWidth, y: (1 - p.y) / 2 * innerHeight, vis: p.z < 1 && p.z > -1 }; }

// ---------------- overlays (labels, badges, bubbles) ----------------
const ov = $('#ov'); let lblEls = [], bdgEls = new Map(), bubbles = [];
function updateLabels() {
  const k = innerHeight / (2 * Math.tan(THREE.MathUtils.degToRad(camera.fov / 2)));
  nat.forEach((n, i) => {
    let el = lblEls[i]; if (!el) { el = document.createElement('div'); el.className = 'lbl'; ov.appendChild(el); lblEls[i] = el; }
    const c = cent[i]; if (!n.alive || !c || n.tiles < 25 || state === 'menu') { el.style.display = 'none'; return; }
    const ti = Math.round(c.y) * W + Math.round(c.x), wp = new THREE.Vector3(c.x - W / 2 + .5, Math.max(0, topH(ti)) + 7, c.y - H / 2 + .5);
    const d = camera.position.distanceTo(wp), px = Math.sqrt(n.tiles) * .38 * k / d; const p = project(wp);
    if (!p.vis || px < 10) { el.style.display = 'none'; return; }
    const fs = Math.min(42, px); el.style.display = 'block'; el.style.fontSize = fs + 'px';
    const html = `${esc(n.name)}<small style="font-size:${Math.max(10, fs * .55)}px;color:${n.me ? '#ffe39a' : '#fff'}">${fmt(n.troops)} troops</small>`;
    if (el._h !== html) { el.innerHTML = html; el._h = html; }
    el.style.transform = `translate(${p.x}px,${p.y}px) translate(-50%,-50%)`;
  });
  // building badges
  const seen = new Set();
  for (const b of bld) {
    if (b.dead) continue; seen.add(b.id); let el = bdgEls.get(b.id); if (!el) { el = document.createElement('div'); el.className = 'bdg'; ov.appendChild(el); bdgEls.set(b.id, el); }
    const wp = wpos(b.tile); wp.y += b.type === 'city' ? 2.6 + b.lvl * .7 : 3.8; const d = camera.position.distanceTo(wp);
    if (d > 150 || state === 'menu') { el.style.display = 'none'; continue; } const p = project(wp); if (!p.vis) { el.style.display = 'none'; continue; }
    const ic = b.type === 'city' ? (b.capital ? '★' : '◆') : b.type === 'fact' ? '⚙' : '⛨'; const t = `${ic} ${b.lvl}${b.type === 'base' && (b.tank || b.msl || b.amd) ? ` · ${b.tank ? 'T' + b.tank : ''}${b.msl ? ' M' + b.msl : ''}${b.amd ? ' A' + b.amd : ''}` : ''}`;
    if (el._t !== t) { el.textContent = t; el._t = t; el.style.color = b.owner === me ? '#ffe39a' : '#fff'; el.style.borderColor = css(nat[b.owner].col); }
    el.style.display = 'block'; el.style.transform = `translate(${p.x}px,${p.y}px) translate(-50%,-100%)`;
  }
  for (const [id, el] of bdgEls) if (!seen.has(id)) { el.remove(); bdgEls.delete(id); }
  for (const u of bubbles) { const p = project(u.wp); u.el.style.display = p.vis ? 'grid' : 'none'; u.el.style.transform = `translate(${p.x}px,${p.y}px) translate(-50%,-100%) translateY(${Math.sin(perf / 260 + u.ph) * 5}px) rotate(-45deg)`; }
}
let bubT = 12;
function bubbleTick(dt) {
  bubT -= dt; for (const u of bubbles) { u.ttl -= dt; if (u.ttl <= 0) { u.el.remove(); u.gone = true; } } bubbles = bubbles.filter(u => !u.gone);
  if (bubT > 0 || bubbles.length >= 3) return; bubT = 10 + rnd() * 10;
  const mine = bld.filter(b => !b.dead && b.owner === me && b.type !== 'base'); if (!mine.length) return;
  const b = mine[(rnd() * mine.length) | 0], val = Math.round(30 + nat[me].mInc * 8 * (b.type === 'fact' ? 1.3 : 1));
  const el = document.createElement('div'); el.className = 'bub'; el.innerHTML = `<span>+$${val}</span>`; el.title = 'Collect';
  const wp = wpos(b.tile); wp.y += 3.5; const u = { el, wp, val, ttl: 10, ph: rnd() * 6 };
  el.onpointerdown = e => { e.stopPropagation(); nat[me].money += val; el.remove(); u.gone = true; note('💰', `+$${val} collected`, b.type === 'fact' ? 'Export deal from your factory.' : 'Taxes from your city.', null, 2.5); };
  ov.appendChild(el); bubbles.push(u);
}

// ---------------- UI ----------------
function note(icon, title, text, buttons, ttl = 5) {
  const el = document.createElement('div'); el.className = 'nt pn'; el.innerHTML = `<div class="ni">${icon}</div><div style="flex:1"><b>${esc(title)}</b><p>${esc(text)}</p>${buttons ? '<div class="bt"></div>' : ''}</div>`;
  if (buttons) { const bt = el.querySelector('.bt'); for (const [l, f] of buttons) { const b = document.createElement('button'); b.textContent = l; b.onclick = () => { f(); el.remove(); }; bt.appendChild(b); } }
  const nt = $('#notes'); nt.prepend(el); while (nt.children.length > 5) nt.lastChild.remove();
  setTimeout(() => { el.style.opacity = 0; setTimeout(() => el.remove(), 500); }, ttl * 1000);
}
function hud() {
  if (me < 0) return; const n = nat[me], st = stats(n);
  $('#rM').textContent = money(n.money); $('#rMi').textContent = `+${st.moneyInc.toFixed(1)}/s`;
  $('#rT').textContent = fmt(n.troops); $('#rTi').textContent = `/ ${fmt(st.maxT)}`;
  $('#rP').textContent = fmt(st.pop); $('#rPi').textContent = `+${st.popInc.toFixed(0)}/s`;
  $('#rL').textContent = (n.tiles / landTotal * 100).toFixed(1) + '%'; $('#rLi').textContent = `goal ${(cfg.win * 100) | 0}%`;
  $('#day').textContent = 'Day ' + (Math.floor(time / 3) + 1);
  $('#cC').textContent = money(COST.city(me)); $('#cF').textContent = money(COST.fact(me)); $('#cB').textContent = money(COST.base(me));
  const ms = bld.filter(b => !b.dead && b.owner === me && b.type === 'base' && b.msl); const rd = ms.filter(b => b.cd <= 0);
  $('#cMs').textContent = !ms.length ? 'locked' : rd.length ? 'ready ' + rd.length : Math.ceil(Math.min(...ms.map(b => b.cd))) + 's';
  document.querySelector('.bb[data-m=missile]').classList.toggle('off', !ms.length);
  for (const k of ['city', 'fact', 'base']) document.querySelector(`.bb[data-m=${k}]`).classList.toggle('off', n.money < COST[k](me));
  const c = $('#cease'); if (time < cease) { c.classList.remove('hide'); c.textContent = `Ceasefire · ${Math.ceil(cease - time)}s · expand into empty land`; } else c.classList.add('hide');
}
let pct = 40; const setPct = v => { pct = clamp(v, 5, 100); $('#pct').value = pct; $('#pv').textContent = pct + '%'; document.querySelectorAll('#qb button').forEach(b => b.classList.toggle('on', +b.dataset.v === pct)); };
$('#pct').oninput = e => setPct(+e.target.value); document.querySelectorAll('#qb button').forEach(b => b.onclick = () => setPct(+b.dataset.v));
function setMode(m) {
  if (m === 'missile' && !bld.some(b => !b.dead && b.owner === me && b.type === 'base' && b.msl)) { note('🚀', 'Missiles locked', 'Build a military base and unlock the missile module first.', null, 4); m = null; }
  mode = mode === m ? null : m; document.querySelectorAll('.bb').forEach(b => b.classList.toggle('on', b.dataset.m === mode));
  const h = $('#hint'); const T = { city: 'Click your territory to build a city · Esc to cancel', fact: 'Click your territory to build a factory · Esc to cancel', base: 'Click your territory to build a military base (blue = protection radius)', missile: 'Click an enemy target inside the red range · Esc to cancel' };
  if (mode) { h.textContent = T[mode]; h.classList.remove('hide'); } else h.classList.add('hide'); refreshOverlay();
}
document.querySelectorAll('.bb').forEach(b => b.onclick = () => setMode(b.dataset.m));
$('#cP').onclick = togglePause; function togglePause() { paused = !paused; $('#cP').textContent = paused ? '▶' : '❚❚'; $('#cP').classList.toggle('on', paused); }
document.querySelectorAll('.clock [data-s]').forEach(b => b.onclick = () => { speed = +b.dataset.s; document.querySelectorAll('.clock [data-s]').forEach(x => x.classList.toggle('on', x === b)); });
addEventListener('keydown', e => {
  if (state !== 'play' || e.target.tagName === 'INPUT') return; if (e.key >= '1' && e.key <= '4') setPct([25, 50, 75, 100][e.key - 1]);
  if (e.code === 'Space') { e.preventDefault(); togglePause(); } if (e.key === 'Escape') { setMode(null); closeSide(); }
  const km = { c: 'city', f: 'fact', b: 'base', m: 'missile' }[e.key.toLowerCase()]; if (km) setMode(km);
});
// ---- side panel ----
function openSide(title, html, p) { panel = p; $('#sT').textContent = title; const sb = $('#sb'), st = sb.scrollTop; sb.innerHTML = html; sb.scrollTop = st; $('#side').classList.remove('hide'); }
function closeSide() { $('#side').classList.add('hide'); panel = null; sel = null; refreshOverlay(); }
$('#sX').onclick = closeSide;
function refreshPanel() { if (!panel) return; const p = panel; if (p.k === 'b') showB(p.b); else if (p.k === 'n') showNation(p.t); else if (p.k === 'land') showLand(p.i); else if (p.k === 'dip') showDip(); else if (p.k === 'ally') showAlly(); else if (p.k === 'rank') showRank(); }
const lvBar = l => `<div class="lv">${Array.from({ length: 10 }, (_, k) => `<i class="${k < l ? 'f' : ''}"></i>`).join('')}</div>`;
const actB = (label, cost, a, cls = '', dis = false, small = '') => `<button class="act ${cls}" data-a="${a}" ${dis ? 'disabled' : ''}><span>${label}${small ? `<small>${small}</small>` : ''}</span>${cost != null ? `<em>${cost}</em>` : ''}</button>`;
const ICO = { tank: '<svg viewBox="0 0 24 24" fill="none" stroke="#e8c47a" stroke-width="2"><rect x="3" y="12" width="18" height="6" rx="3"/><path d="M7 12V9h7v3M14 10h7"/></svg>', msl: '<svg viewBox="0 0 24 24" fill="none" stroke="#ff8a7a" stroke-width="2"><path d="M12 2c2 2 3 5 3 9v7H9v-7c0-4 1-7 3-9zM9 15l-3 4h3M15 15l3 4h-3"/></svg>', amd: '<svg viewBox="0 0 24 24" fill="none" stroke="#7cd3ff" stroke-width="2"><path d="M4 14a8 8 0 0116 0z"/><path d="M12 14v6M8 21h8M12 6l4-3"/></svg>' };
function showB(b) {
  if (b.dead) return closeSide(); sel = { b }; const n = nat[me], mine = b.owner === me, O = nat[b.owner]; let h = '';
  const ttl = b.type === 'city' ? (b.capital ? 'Capital city' : 'City') : b.type === 'fact' ? 'Factory' : 'Military base';
  h += `<div class="sec"><div class="kv">Owner <b style="color:${css(O.col)}">${esc(O.name)}</b></div><div class="kv">Level <b>${b.lvl} / 10</b></div>${lvBar(b.lvl)}</div>`;
  if (b.type === 'city') {
    const nx = POP_T[b.lvl] ?? POP_CAP, pv = POP_T[b.lvl - 1], pr = b.lvl >= 10 ? 100 : (b.pop - pv) / (nx - pv) * 100;
    h += `<div class="sec"><h4 class="cd">Population</h4><div class="kv">Residents <b>${fmt(b.pop)}</b></div><div class="kv">Growth <b>+${cityGrow(b).toFixed(1)}/s</b></div><div class="prog"><i style="width:${clamp(pr, 0, 100)}%"></i></div><div class="kv" style="font-size:12.5px">${b.lvl >= 10 ? 'Max level reached' : `Next level at ${fmt(nx)} residents`}</div></div>
    <div class="sec"><h4 class="cd">Output</h4><div class="kv">Troops <b>+${cityTroop(b.lvl).toFixed(1)}/s</b></div><div class="kv">Army limit <b>+${fmt(250 * b.lvl)}</b></div><div class="kv">Taxes <b>+$${(.25 * b.lvl).toFixed(2)}/s</b></div></div>`;
    if (mine && b.lvl < 10) h += actB('Fund housing', money(COST.house(b)), 'house:' + b.id, 'g', n.money < COST.house(b), '+20% of residents needed for next level');
  } else if (b.type === 'fact') {
    const tr = tradeCount(b.owner);
    h += `<div class="sec"><h4 class="cd">Trade</h4><div class="kv">Income <b>+$${(factInc(b.lvl) * (1 + .15 * tr)).toFixed(2)}/s</b></div><div class="kv">Trade partners <b>${tr} (+${tr * 15}%)</b></div></div>`;
    if (mine) h += b.lvl < 10 ? actB(`Upgrade to level ${b.lvl + 1}`, money(COST.factUp(b.lvl)), 'fup:' + b.id, 'g', n.money < COST.factUp(b.lvl), `Income → +$${(factInc(b.lvl + 1) * (1 + .15 * tr)).toFixed(2)}/s`) : '<div class="kv">Fully upgraded</div>';
  } else {
    h += `<div class="sec"><h4 class="cd">Defence</h4><div class="kv">Protection radius <b>${baseR(b).toFixed(1)}</b></div><div class="kv">Defence bonus <b>+${Math.round((baseDef(b) - 1) * 100)}%</b></div>${b.amd ? `<div class="kv">Air-defence radius <b>${amdR(b).toFixed(1)}</b></div><div class="kv">Intercept chance <b>${Math.round(amdP(b) * 100)}%</b></div>` : ''}${b.msl ? `<div class="kv">Missile range <b>${mslR(b).toFixed(0)}</b></div><div class="kv">Missile ${b.cd > 0 ? 'reloading' : 'ready'} <b>${b.cd > 0 ? Math.ceil(b.cd) + 's' : '✓'}</b></div>` : ''}</div>`;
    if (mine) {
      h += b.lvl < 10 ? actB(`Upgrade base to level ${b.lvl + 1}`, money(COST.baseUp(b.lvl)), 'bup:' + b.id, 'g', n.money < COST.baseUp(b.lvl), 'Bigger radius, stronger defence, higher module cap') : '';
      h += `<div class="sec" style="margin-top:14px"><h4 class="cd">Modules (max level = base level)</h4><div class="mods">` + [['tank', 'Tanks', `+${b.tank * 3}% attack`], ['msl', 'Missiles', b.msl ? `range ${mslR(b) | 0}` : 'strike enemies'], ['amd', 'Anti-missile', b.amd ? `${Math.round(amdP(b) * 100)}% stop` : 'shield area']].map(([k, l, d]) => {
        const lv = b[k], c = COST[k](lv), can = lv < b.lvl && n.money >= c; return `<div class="mod">${ICO[k]}<b>${l} ${lv}</b><small>${d}</small><button data-a="mod:${k}:${b.id}" ${can ? '' : 'disabled'}>${lv >= 10 ? 'MAX' : lv >= b.lvl ? 'Base lvl ' + (lv + 1) : (lv ? 'Upgrade ' : 'Unlock ') + money(c)}</button></div>`;
      }).join('') + `</div></div>`;
      if (b.msl) h += actB('Launch missile', money(COST.strike(b)), 'aim', 'r', b.cd > 0 || n.money < COST.strike(b), b.cd > 0 ? `Reloading ${Math.ceil(b.cd)}s` : 'Pick a target in the red range');
    }
  }
  if (!mine) { const src = missileSource(b.tile); if (src) h += actB('Missile strike here', money(COST.strike(src)), 'strike:' + b.tile, 'r', nat[me].money < COST.strike(src)); h += actB(`View ${esc(O.name)}`, null, 'nat:' + b.owner); }
  if (mine && !b.capital) h += actB('Demolish', null, 'demo:' + b.id, 'r');
  openSide(ttl, h, { k: 'b', b }); refreshOverlay();
}
function showLand(i) {
  sel = null; const o = owner[i]; let h = '';
  if (o === me) { h = `<div class="sec"><div class="kv">Terrain <b>${terr[i] ? 'Hills' : 'Plains'}</b></div><div class="kv">Protected by base <b>${protOwner[i] === me ? '+' + Math.round((defMul[i] - 1) * 100) + '%' : 'no'}</b></div></div>`;
    const ok = canPlace(me, i); h += ok ? ['city', 'fact', 'base'].map(t => actB('Build ' + (t === 'fact' ? 'factory' : t === 'base' ? 'military base' : 'city') + ' here', money(COST[t](me)), 'build:' + t + ':' + i, 'g', nat[me].money < COST[t](me))).join('') : '<div class="kv">Too close to another building (min 4 tiles apart).</div>'; openSide('Your territory', h, { k: 'land', i }); }
  else { h = `<div class="sec"><div class="kv">Terrain <b>${terr[i] ? 'Hills — costs 70% more' : 'Plains'}</b></div></div>` + actB(`Send ${pct}% troops`, fmt(nat[me].troops * pct / 100), 'atk:-1', 'g', false, 'Expand into empty land'); openSide('Unclaimed land', h, { k: 'land', i }); }
}
function relBar(r) { const w = Math.abs(r) / 2, c = r >= 0 ? 'var(--teal)' : 'var(--red)'; return `<div class="relb"><i style="left:${r >= 0 ? 50 : 50 - w}%;width:${w}%;background:${c}"></i></div>`; }
const tieIcons = t => `<div class="ties"><span class="${hasTie(me, t, 1) ? 'y' : ''}" title="Diplomatic ties">🏛️</span><span class="${hasTie(me, t, 2) ? 'y' : ''}" title="Trade">💱</span><span class="${hasTie(me, t, 4) ? 'y' : ''}" title="Military pact">🛡️</span><span class="${sameAlly(me, t) ? 'y' : ''}" title="Alliance">⭐</span></div>`;
function showNation(t) {
  if (t === me) return showRank(); const T = nat[t]; if (!T) return; sel = null; const n = nat[me], r = R(me, t), A = allyOf(t);
  const cities = countB(t, 'city'), facts = countB(t, 'fact'), bases = countB(t, 'base');
  let h = `<div class="sec"><div class="kv">Troops <b>${fmt(T.troops)}</b></div><div class="kv">Territory <b>${(T.tiles / landTotal * 100).toFixed(1)}%</b></div><div class="kv">Cities · Factories · Bases <b>${cities} · ${facts} · ${bases}</b></div><div class="kv">Alliance <b>${A ? esc(A.name) : '—'}</b></div>
  <div class="kv">Relations with you <b style="color:${r >= 0 ? '#69e0c9' : '#ff9d93'}">${r > 50 ? 'Friendly' : r > 15 ? 'Warm' : r > -15 ? 'Neutral' : r > -50 ? 'Cold' : 'Hostile'} (${r | 0})</b></div>${relBar(r)}
  <div style="margin-top:10px">${tieIcons(t)}</div>${atWar(me, t) ? '<span class="tag war">AT WAR</span>' : ''}</div>`;
  if (!T.alive) h += '<div class="kv">This nation has fallen.</div>';
  else {
    h += '<div class="sec"><h4 class="cd">Diplomacy</h4>';
    h += hasTie(me, t, 1) ? actB('Close embassy', null, 'cut:1:' + t, '', false, 'Ends all ties') : actB('Open embassy', money(60), 'prop:dip:' + t, 'g', n.money < 60 || atWar(me, t), 'Diplomatic ties · relations improve over time');
    h += hasTie(me, t, 2) ? actB('Cancel trade deal', null, 'cut:2:' + t) : actB('Propose trade deal', 'free', 'prop:trade:' + t, 'g', !hasTie(me, t, 1), '+15% factory income each, +$0.4/s');
    h += hasTie(me, t, 4) ? actB('Cancel military pact', null, 'cut:4:' + t) : actB('Propose military pact', money(120), 'prop:mil:' + t, 'g', !hasTie(me, t, 1) || n.money < 120, 'No attacks between you; they help when you are attacked');
    const mA = allyOf(me);
    h += sameAlly(me, t) ? '' : actB(mA ? `Invite to ${esc(mA.name)}` : 'Form alliance', null, 'prop:ally:' + t, 'g', !hasTie(me, t, 4) || (mA && mA.members.length >= 5), 'Needs a military pact · max 5 members');
    h += actB('Send gift', money(200), 'gift:' + t, '', n.money < 200, 'Relations +15');
    h += '</div><div class="sec"><h4 class="cd">War</h4>';
    if (sameAlly(me, t)) h += '<div class="kv">You are allies — leave the alliance to attack.</div>';
    else if (hasTie(me, t, 4)) h += '<div class="kv">Military pact — cancel it to attack.</div>';
    else h += actB(atWar(me, t) ? `Attack with ${pct}% troops` : `Declare war & attack (${pct}%)`, fmt(n.troops * pct / 100), 'atk:' + t, 'r', time < cease || !(adj[me] && adj[me][t]), !(adj[me] && adj[me][t]) ? 'You must share a border' : time < cease ? 'Ceasefire' : 'Breaks all ties');
    h += '</div>';
  }
  openSide(T.name, h, { k: 'n', t });
}
function showDip() {
  $('#dD').classList.add('hide'); const list = nat.filter(x => x.alive && !x.me).sort((a, b) => R(me, b.id) - R(me, a.id));
  const h = `<div class="sec"><div class="kv">Trade partners <b>${tradeCount(me)}</b></div><div class="kv">Alliance <b>${allyOf(me) ? esc(allyOf(me).name) : '—'}</b></div></div>` + list.map(x => { const r = R(me, x.id), A = allyOf(x.id); return `<div class="nat" data-a="nat:${x.id}"><i style="background:${css(x.col)}"></i><div class="nm"><b>${esc(x.name)}</b><small>${r | 0} · ${(x.tiles / landTotal * 100).toFixed(1)}%${atWar(me, x.id) ? ' · <span style="color:#ff9d93">war</span>' : ''}${A ? ' · ' + esc(A.name) : ''}</small>${relBar(r)}</div>${tieIcons(x.id)}</div>`; }).join('');
  openSide('Diplomacy', h, { k: 'dip' });
}
function showAlly() {
  const A = allyOf(me); let h = '';
  if (A) {
    h += `<div class="sec"><h4 class="cd">${esc(A.name)} · ${A.members.length}/5</h4>` + A.members.map(m => `<div class="nat" data-a="nat:${m}"><i style="background:${css(nat[m].col)}"></i><div class="nm"><b>${esc(nat[m].name)}${m === me ? ' (you)' : ''}</b><small>${fmt(nat[m].troops)} troops · ${(nat[m].tiles / landTotal * 100).toFixed(1)}%</small></div></div>`).join('') + '</div>';
    const sumL = A.members.reduce((q, m) => q + nat[m].tiles, 0); h += `<div class="kv">Alliance territory <b>${(sumL / landTotal * 100).toFixed(1)}%</b></div>`;
    h += '<div class="sec" style="margin-top:12px"><h4 class="cd">Invite (needs military pact)</h4>' + (nat.filter(x => x.alive && !x.me && !A.members.includes(x.id) && hasTie(me, x.id, 4)).map(x => actB('Invite ' + esc(x.name), null, 'prop:ally:' + x.id, 'g', A.members.length >= 5)).join('') || '<div class="kv">Sign military pacts in Diplomacy first.</div>') + '</div>';
    h += actB('Leave alliance', null, 'leave', 'r');
  } else {
    h += `<div class="sec"><p style="color:var(--mu);font-size:14px;line-height:1.5">Alliances have up to <b style="color:var(--tx)">5 members</b>. Members never attack each other, share air defence, and join wars when a member is attacked.</p></div>
    <div class="sec"><h4 class="cd">Create an alliance</h4><input class="inp" id="alN" maxlength="22" placeholder="Alliance name"><div style="height:6px"></div>` + (nat.filter(x => x.alive && !x.me && hasTie(me, x.id, 4) && !allyOf(x.id)).map(x => actB('Found with ' + esc(x.name), null, 'found:' + x.id, 'g')).join('') || '<div class="kv">You need a military pact with a nation that has no alliance.</div>') + '</div>';
  }
  const others = alliances.filter(x => x !== A);
  if (others.length) h += '<div class="sec"><h4 class="cd">Other alliances</h4>' + others.map(x => `<div style="margin-bottom:8px"><b>${esc(x.name)}</b> <span class="tag al">${x.members.length}/5</span><div>${x.members.map(m => `<span class="tag" style="border-left:3px solid ${css(nat[m].col)}">${esc(nat[m].name)}</span>`).join('')}</div>${!A && x.members.length < 5 ? actB('Request to join', null, 'join:' + alliances.indexOf(x), 'g') : ''}</div>`).join('') + '</div>';
  openSide('Alliance', h, { k: 'ally' });
}
function showRank() {
  const list = nat.filter(x => x.alive).sort((a, b) => b.tiles - a.tiles);
  const h = list.map((x, k) => `<div class="nat" data-a="nat:${x.id}" style="${x.me ? 'background:rgba(232,196,122,.14)' : ''}"><b style="width:22px;color:var(--mu)">${k + 1}</b><i style="background:${css(x.col)}"></i><div class="nm"><b>${esc(x.name)}${x.me ? ' (you)' : ''}</b><small>${fmt(x.troops)} troops · ${countB(x.id, 'city')} cities${allyOf(x.id) ? ' · ' + esc(allyOf(x.id).name) : ''}</small></div><b>${(x.tiles / landTotal * 100).toFixed(1)}%</b></div>`).join('');
  openSide('Rankings', h, { k: 'rank' });
}
$('#tD').onclick = () => panel && panel.k === 'dip' ? closeSide() : showDip();
$('#tA').onclick = () => panel && panel.k === 'ally' ? closeSide() : showAlly();
$('#tL').onclick = () => panel && panel.k === 'rank' ? closeSide() : showRank();
$('#sb').addEventListener('click', e => { const el = e.target.closest('[data-a]'); if (!el || el.disabled) return; doAct(el.dataset.a); });
function doAct(a) {
  const [k, x, y] = a.split(':'), n = nat[me];
  if (k === 'nat') return showNation(+x);
  if (k === 'house') { const b = bld[+x], c = COST.house(b); if (n.money < c) return; n.money -= c; const nx = POP_T[b.lvl] ?? POP_CAP; b.pop += (nx - POP_T[b.lvl - 1]) * .2; const l = b.lvl; b.lvl = cityLvl(b.pop); if (l !== b.lvl) makeMesh(b); }
  if (k === 'fup') { const b = bld[+x], c = COST.factUp(b.lvl); if (n.money < c || b.lvl >= 10) return; n.money -= c; b.lvl++; makeMesh(b); }
  if (k === 'bup') { const b = bld[+x], c = COST.baseUp(b.lvl); if (n.money < c || b.lvl >= 10) return; n.money -= c; b.lvl++; recomputeProt(); makeMesh(b); }
  if (k === 'mod') { const b = bld[+y], c = COST[x](b[x]); if (n.money < c || b[x] >= b.lvl) return; n.money -= c; b[x]++; makeMesh(b); if (x === 'msl' && b[x] === 1) note('🚀', 'Missiles unlocked', 'Use the Missile button to strike enemies in range.', null, 5); }
  if (k === 'demo') { destroyB(bld[+x]); return closeSide(); }
  if (k === 'aim') return setMode('missile');
  if (k === 'strike') { const src = missileSource(+x); if (src && fireMissile(src, +x)) note('🚀', 'Missile launched', 'Impact in a few seconds.', null, 3); }
  if (k === 'build') { const b = place(me, x, +y); if (b) { note('🏗️', 'Construction complete', x === 'fact' ? 'Factory is producing money.' : x === 'base' ? 'Base is protecting the area.' : 'New city founded.', null, 3); showB(b); return; } }
  if (k === 'atk') { const t = +x; if (t >= 0) { if (!canAttack(me, t)) return; if (!(adj[me] && adj[me][t])) return note('ℹ️', 'No border', `You don't border ${nat[t].name}.`, null, 3); } attackTarget(t); }
  if (k === 'prop') { const t = +y; const c = x === 'dip' ? 60 : x === 'mil' ? 120 : 0; if (n.money < c) return; if (accepts(t, me, x)) { n.money -= c; acceptOffer(t, x); } else { addRel(me, t, -3); note('✋', `${nat[t].name} declined`, x === 'ally' ? 'Relations are not strong enough (or they are in another alliance).' : 'Improve relations first (embassy, trade, gifts).', null, 4); } }
  if (k === 'cut') { setTie(me, +y, +x === 1 ? 7 : +x, false); addRel(me, +y, -10); if (+x === 1 || +x === 4) { const A = allyOf(me); if (A && A.members.includes(+y)) { /* leaving alliance not forced */ } } }
  if (k === 'gift') { if (n.money < 200) return; n.money -= 200; nat[+x].money += 200; addRel(me, +x, 15); note('🎁', 'Gift sent', `${nat[+x].name} appreciates it.`, null, 3); }
  if (k === 'leave') { leaveAlliance(me); note('⭐', 'You left the alliance', '', null, 3); }
  if (k === 'found') { const nm = ($('#alN') && $('#alN').value.trim()) || null; if (accepts(+x, me, 'ally')) { const A = newAlliance(me, +x, nm); note('⭐', `${A.name} founded`, `With ${nat[+x].name}.`, null, 4); } else note('✋', `${nat[+x].name} declined`, 'Relations must be above 40.', null, 4); }
  if (k === 'join') { const A = alliances[+x]; if (!A) return; const avg = A.members.reduce((q, m) => q + R(me, m), 0) / A.members.length; if (A.members.length < 5 && avg > 35) { joinAlliance(me, A); note('⭐', `Joined ${A.name}`, '', null, 4); } else note('✋', 'Request refused', `Average relations with members must be above 35 (now ${avg | 0}).`, null, 4); }
  refreshPanel();
}
function attackTarget(t) {
  const n = nat[me]; if (t >= 0 && time < cease) return note('🕊️', 'Ceasefire', `You can attack nations in ${Math.ceil(cease - time)}s.`, null, 3);
  const amt = n.troops * pct / 100; if (amt < 1) return note('ℹ️', 'Not enough troops', '', null, 2); launch(me, t, amt);
}
// ---------------- input ----------------
let hoverTile = -1, down = null, perf = 0, lastHover = 0;
const cvs = $('#gl');
cvs.addEventListener('pointerdown', e => { down = { x: e.clientX, y: e.clientY, t: performance.now(), b: e.button }; });
cvs.addEventListener('pointerup', e => { if (!down) return; const mv = Math.abs(e.clientX - down.x) + Math.abs(e.clientY - down.y); if (mv < 7 && down.b === 0 && performance.now() - down.t < 600) onClick(pickTile(e.clientX, e.clientY)); down = null; });
cvs.addEventListener('pointermove', e => { if (e.pointerType !== 'mouse') return; const t = performance.now(); if (t - lastHover < 40) return; lastHover = t; onHover(e.clientX, e.clientY); });
cvs.addEventListener('pointerleave', () => { $('#tip').style.display = 'none'; });
cvs.addEventListener('contextmenu', e => e.preventDefault());
function borders(a, t) { return !!(adj[a] && adj[a][t]); }
function bordersNow(a, t) { for (let i = 0; i < N; i++) { if (owner[i] !== t) continue; const x = i % W; if ((i >= W && owner[i - W] === a) || (i < N - W && owner[i + W] === a) || (x > 0 && owner[i - 1] === a) || (x < W - 1 && owner[i + 1] === a)) return true; } return false; }
function onClick(i) {
  if (i < 0) return;
  if (state === 'pick') { if (owner[i] !== -1) return note('ℹ️', 'Pick green land', 'Your capital must be on unclaimed land.', null, 3); return begin(i); }
  if (state !== 'play') return; const o = owner[i];
  if (mode === 'city' || mode === 'fact' || mode === 'base') { const b = place(me, mode, i); if (b) { setMode(null); showB(b); } else note('ℹ️', 'Cannot build here', owner[i] !== me ? 'Build on your own territory.' : nat[me].money < COST[mode](me) ? 'Not enough money.' : 'Too close to another building.', null, 3); return; }
  if (mode === 'missile') { if (o < 0 || o === me) return note('ℹ️', 'Pick an enemy tile', '', null, 2); if (!canAttack(me, o)) return note('ℹ️', 'Not allowed', 'You have a pact or alliance with them.', null, 3); const src = missileSource(i); if (!src) return note('ℹ️', 'Out of range', 'Target must be inside a ready base\'s red range.', null, 3); if (nat[me].money < COST.strike(src)) return note('ℹ️', 'Not enough money', '', null, 2); if (fireMissile(src, i)) { note('🚀', 'Missile launched', `Target: ${nat[o].name}`, null, 3); setMode(null); } return; }
  if (o === -2) { closeSide(); return; }
  if (bAt[i] >= 0 && o === me) return showB(bld[bAt[i]]);
  // proximity select of own building (3D models cover neighbours)
  if (o === me) { for (let dy = -1; dy <= 1; dy++) for (let dx = -1; dx <= 1; dx++) { const j = i + dy * W + dx; if (j >= 0 && j < N && bAt[j] >= 0 && bld[bAt[j]].owner === me) return showB(bld[bAt[j]]); } return showLand(i); }
  if (o === -1) { if (!bordersNow(me, -1) || !bordersNowTile(i)) { showLand(i); return note('ℹ️', 'Too far', 'Expand towards land that touches your border.', null, 3); } attackTarget(-1); return showLand(i); }
  // nation
  if (bAt[i] >= 0) showB(bld[bAt[i]]); else showNation(o);
  const tied = hasTie(me, o, 7) || sameAlly(me, o);
  if (!tied && canAttack(me, o) && bordersNow(me, o)) attackTarget(o);
}
function bordersNowTile(i) { // is there a path: does neutral region at i touch me? approximate: neutral touches me anywhere
  return adj[me] && adj[me][-1];
}
function onHover(cx, cy) {
  const i = pickTile(cx, cy), tp = $('#tip'); if (i !== hoverTile) { hoverTile = i; if (mode) refreshOverlay(); }
  if (i < 0 || state !== 'play') { tp.style.display = 'none'; return; } const o = owner[i]; if (o === -2) { tp.style.display = 'none'; return; }
  let h; if (o === -1) h = `<b>Unclaimed land</b><span>${terr[i] ? 'Hills · costly' : 'Plains'}</span>`; else { const n = nat[o]; h = `<b style="color:${css(n.col)}">${esc(n.name)}${n.me ? ' (you)' : ''}</b><span>${fmt(n.troops)} troops${protOwner[i] === o && defMul[i] > 1 ? ' · base +' + Math.round((defMul[i] - 1) * 100) + '%' : ''}${!n.me && sameAlly(me, o) ? ' · ally' : ''}</span>`; }
  if (bAt[i] >= 0) { const b = bld[bAt[i]]; h += `<span>${b.type === 'city' ? 'City' : b.type === 'fact' ? 'Factory' : 'Military base'} · level ${b.lvl}</span>`; }
  tp.innerHTML = h; tp.style.display = 'block'; tp.style.left = Math.min(innerWidth - tp.offsetWidth - 8, cx + 14) + 'px'; tp.style.top = (cy + 16) + 'px';
}
// ---------------- flow ----------------
function setupMenu() {
  const sw = $('#sw'); PCOL.forEach((c, i) => { const b = document.createElement('button'); b.style.background = c[0]; b.onclick = () => { cfg.color = i; [...sw.children].forEach((x, j) => x.classList.toggle('on', j === i)); }; sw.appendChild(b); }); sw.children[0].classList.add('on');
  document.querySelectorAll('.seg').forEach(s => s.querySelectorAll('button').forEach(b => b.onclick = () => { s.querySelectorAll('button').forEach(x => x.classList.toggle('on', x === b)); cfg[s.dataset.k] = +b.dataset.v; }));
  try { const n = localStorage.getItem('pd_name'); if (n) $('#nm').value = n; } catch (e) { }
  $('#start').onclick = () => { $('#menu').classList.add('hide'); newGame(); };
  $('#again').onclick = () => { $('#end').classList.add('hide'); location.reload(); };
}
function resetWorld() {
  nat = []; atk = []; bld = []; missiles = []; alliances = []; time = 0; me = -1; mode = null; sel = null; panel = null;
  lblEls.forEach(e => e.remove()); lblEls = []; bdgEls.forEach(e => e.remove()); bdgEls.clear(); bubbles.forEach(u => u.el.remove()); bubbles = []; cent = []; adj = [];
  Object.keys(MAT).filter(k => k[0] === 'n').forEach(k => delete MAT[k]);
}
function newGame() {
  seed = (Math.random() * 2 ** 31) | 0; resetWorld(); genMap(); buildTerrain(); camTo(0, 0, Math.max(W, H) * .95);
  state = 'pick'; $('#pick').classList.remove('hide');
}
function begin(ci) {
  $('#pick').classList.add('hide'); const name = ($('#nm').value.trim() || 'My Empire').slice(0, 16); try { localStorage.setItem('pd_name', name); } catch (e) { }
  const P = mkNation(name, PCOL[cfg.color][1], true); nat.push(P); me = 0; spawn(P, ci);
  const names = [...NAMES].sort(() => rnd() - .5).filter(x => x.toLowerCase() !== name.toLowerCase()); const base = rnd() * 360;
  const land = []; for (let i = 0; i < N; i++) if (owner[i] === -1) land.push(i);
  const spots = [ci], minD = Math.sqrt(landTotal / (cfg.bots + 1)) * .55;
  for (let k = 0; k < cfg.bots; k++) {
    let best = -1, bd = -1; for (let tr = 0; tr < 60; tr++) { const c = land[(rnd() * land.length) | 0]; if (owner[c] !== -1) continue; let d = 1e9; for (const s of spots) d = Math.min(d, dist(c, s)); if (d > bd) { bd = d; best = c; } if (d > minD * 1.6) break; }
    if (best < 0) continue; spots.push(best); let col = hsl((base + k * 137.5) % 360, 50 + rnd() * 25, 46 + rnd() * 12);
    const pc = PCOL[cfg.color][1]; if (Math.abs(col[0] - pc[0]) + Math.abs(col[1] - pc[1]) + Math.abs(col[2] - pc[2]) < 90) col = hsl((base + k * 137.5 + 60) % 360, 60, 50);
    const n = mkNation(names[k % names.length], col, false); nat.push(n); spawn(n, best);
  }
  const n = NN(); rel = new Float32Array(n * n); tie = new Uint8Array(n * n); warT = new Float32Array(n * n);
  for (let a = 0; a < n; a++) for (let b = a + 1; b < n; b++) { const r = rnd() * 30 - 10; rel[a * n + b] = rel[b * n + a] = r; }
  for (const N_ of nat) place(N_.id, 'city', N_.id === me ? ci : spots[N_.id], true);
  paintAll(); scan();
  const p = wpos(ci); camTo(p.x, p.z, Math.max(55, Math.max(W, H) * .32));
  state = 'play'; ['#top', '#build'].forEach(s => $(s).classList.remove('hide'));
  $('#fl').style.background = css(P.col); $('#fn').textContent = name;
  note('👑', `Welcome, ${name}`, 'Expand into empty land during the ceasefire. Build factories for money and cities for troops.', null, 8);
}
function spawn(n, ci) { const r = 3, cx = tx(ci), cy = ty(ci); for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) { if (dx * dx + dy * dy > r * r + 1) continue; const X = cx + dx, Y = cy + dy; if (X < 0 || Y < 0 || X >= W || Y >= H) continue; const i = Y * W + X; if (owner[i] === -1) setOwner(i, n.id); } }
function over(win, msg) {
  if (state !== 'play') return; state = 'over'; const n = nat[me];
  $('#eT').textContent = win ? 'Victory' : 'Defeat'; $('#eT').style.color = win ? 'var(--sand)' : '#ff8a7a'; $('#eS').textContent = msg;
  const rank = nat.filter(x => x.alive).sort((a, b) => b.tiles - a.tiles).indexOf(n) + 1;
  $('#eR').innerHTML = `<div><small>Days</small><b>${Math.floor(time / 3) + 1}</b></div><div><small>Peak territory</small><b>${(n.peak / landTotal * 100).toFixed(1)}%</b></div><div><small>Nations destroyed</small><b>${n.kills}</b></div><div><small>Final rank</small><b>${rank ? '#' + rank : '—'}</b></div>`;
  setTimeout(() => $('#end').classList.remove('hide'), win ? 500 : 1000);
}
function checkWin() {
  if (state !== 'play') return; const n = nat[me];
  if (n.tiles / landTotal >= cfg.win) return over(true, `${n.name} controls ${(n.tiles / landTotal * 100).toFixed(0)}% of the world.`);
  for (const b of nat) if (!b.me && b.alive && b.tiles / landTotal >= cfg.win) return over(false, `${b.name} took ${(cfg.win * 100) | 0}% of the world first.`);
  if (nat.filter(x => x.alive).length === 1 && n.alive) over(true, 'Every rival nation has fallen.');
}
// ---------------- loop ----------------
let last = performance.now(), acc = 0, scanT = 0, hudT = 0, panT = 0;
function loop(t) {
  perf = t; const dt = Math.min(.1, (t - last) / 1000); last = t;
  if (state === 'play' && !paused) { acc += dt * speed; while (acc >= .1) { tick(.1); acc -= .1; scanT += .1; if (scanT >= 1) { scanT = 0; scan(); checkWin(); } } bubbleTick(dt * speed); }
  if (state === 'play') { hudT += dt; if (hudT > .25) { hudT = 0; hud(); } panT += dt; if (panT > 1) { panT = 0; if (panel && !document.querySelector('#sb input:focus')) refreshPanel(); } }
  if (state === 'menu') { controls.target.x = Math.sin(t / 9000) * W * .1; camera.position.x = controls.target.x; }
  if (texDirty && tex) { tex.needsUpdate = true; texDirty = false; }
  updateFX(dt); controls.update(); renderer.render(scene, camera); if (W) updateLabels();
  requestAnimationFrame(loop);
}
// ---------------- boot ----------------
initGL(); setupMenu();
cfg.size = 1; genMap(); buildTerrain(); camTo(0, 0, Math.max(W, H) * .7);
$('#load').classList.add('hide'); $('#menu').classList.remove('hide');
requestAnimationFrame(loop);
window.__pd = { get nat() { return nat; }, get state() { return state; }, get N() { return N; }, get owner() { return owner; }, get bld() { return bld; }, get alliances() { return alliances; }, tick, scan, begin, place, fireMissile, onClick, showB, showNation, showDip, showAlly, doAct, camTo, wpos, setMode, cfg };
