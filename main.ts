// Nyx Rubik solver — two-phase search written from scratch in this session.
// Cube model: cubie state (cp, co, ep, eo). Corners URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB (0..7),
// edges UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR (0..11). Facelet string order U,R,F,D,L,B.
// Basic quarter-turn tables were derived from 3D rotations of the facelets and
// verified against an independent facelet model (solved string, single moves,
// 200 random states: twist sum 0 mod 3, flip sum 0 mod 2, permutation parity).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [1, 0, 0, 2, 2, 0, 0, 1], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [2, 1, 0, 0, 1, 2, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 2, 1, 0, 0, 1, 2, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 2, 1, 0, 0, 1, 2], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U,R,F,D,L,B

function composeMove(a, b) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
const MOVES = [];
for (let f = 0; f < 6; f++) {
  const m1 = BASIC[f], m2 = composeMove(m1, m1), m3 = composeMove(m2, m1);
  MOVES.push(m1, m2, m3);
}
function applyMoveToState(s, m) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = s.cp[m.cp[i]]; co[i] = (s.co[m.cp[i]] + m.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = s.ep[m.ep[i]]; eo[i] = (s.eo[m.ep[i]] + m.eo[i]) % 2; }
  return { cp, co, ep, eo };
}
function invertState(s) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[s.cp[i]] = i; co[s.cp[i]] = (3 - s.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[s.ep[i]] = i; eo[s.ep[i]] = s.eo[i]; }
  return { cp, co, ep, eo };
}
function isSolved(s) {
  for (let i = 0; i < 8; i++) if (s.cp[i] !== i || s.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (s.ep[i] !== i || s.eo[i] !== 0) return false;
  return true;
}

// Facelet slots of each corner / edge position (facelet index = face*9 + r*3 + c).
// Corner slot order: [U/D slot, then the other two in cyclic order]; edge slot order:
// [primary slot (U/D face, else F/B face), other slot].
const CORNER_SLOTS = [[8, 20, 9], [6, 38, 18], [0, 47, 36], [2, 11, 45], [29, 15, 26], [27, 24, 44], [33, 42, 53], [35, 51, 17]];
const EDGE_SLOTS = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const FACE_BIT = { U: 1, R: 2, F: 4, D: 8, L: 16, B: 32 };
const CORNER_MASK = [7, 21, 49, 35, 14, 28, 56, 42];
const EDGE_MASK = [3, 5, 17, 33, 10, 12, 24, 40, 6, 20, 48, 34];
const MASK_TO_CORNER = new Map(CORNER_MASK.map((m, i) => [m, i]));
const MASK_TO_EDGE = new Map(EDGE_MASK.map((m, i) => [m, i]));

function parseCube(str) {
  const s = str.replace(/\s+/g, '');
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let p = 0; p < 8; p++) {
    const sl = CORNER_SLOTS[p];
    let mask = 0;
    for (const i of sl) mask |= FACE_BIT[s[i]];
    cp[p] = MASK_TO_CORNER.get(mask);
    co[p] = sl.findIndex(i => s[i] === 'U' || s[i] === 'D');
  }
  for (let p = 0; p < 12; p++) {
    const sl = EDGE_SLOTS[p];
    let mask = 0;
    for (const i of sl) mask |= FACE_BIT[s[i]];
    const id = MASK_TO_EDGE.get(mask);
    ep[p] = id;
    const ref = id < 4 ? 'U' : id < 8 ? 'D' : id < 10 ? 'F' : 'B';
    eo[p] = s[sl[0]] === ref ? 0 : 1;
  }
  return { cp, co, ep, eo };
}

// ---- Coordinates ----
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const Cnk = [];
for (let n = 0; n <= 12; n++) {
  Cnk.push(new Array(13).fill(0));
  Cnk[n][0] = 1;
  for (let k = 1; k <= n; k++) Cnk[n][k] = Cnk[n - 1][k - 1] + Cnk[n - 1][k];
}
function permEncode(a) {
  let idx = 0;
  const n = a.length;
  for (let i = 0; i < n; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) c++;
    idx += c * FACT[n - 1 - i];
  }
  return idx;
}
function permDecode(idx, n, out) {
  const pool = [];
  for (let i = 0; i < n; i++) pool.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = pool.splice(q, 1)[0];
  }
  return out;
}
function twistEncode(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
function twistDecode(t, co) {
  let s = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; t = (t / 3) | 0; s += co[i]; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
function flipEncode(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = (f << 1) | eo[i];
  return f;
}
function flipDecode(f, eo) {
  let s = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f & 1; f >>= 1; s += eo[i]; }
  eo[11] = s % 2;
  return eo;
}
function sliceEncode(set4) {
  return Cnk[set4[0]][1] + Cnk[set4[1]][2] + Cnk[set4[2]][3] + Cnk[set4[3]][4];
}
function sliceDecode(idx, out) {
  let k = 4, x = idx;
  for (let n = 11; n >= 0 && k > 0; n--) {
    if (Cnk[n][k] <= x) { out[k - 1] = n; x -= Cnk[n][k]; k--; }
  }
  return out;
}
function rootCoords(s) {
  const tw = twistEncode(s.co), fl = flipEncode(s.eo);
  const set4 = [];
  for (let i = 0; i < 12; i++) if (s.ep[i] >= 8) set4.push(i);
  const sl = sliceEncode(set4);
  const cp = permEncode(s.cp);
  const e8 = [];
  for (let i = 0; i < 8; i++) e8.push(s.ep[i]);
  const ep8 = permEncode(e8);
  const sp = permEncode([s.ep[8] - 8, s.ep[9] - 8, s.ep[10] - 8, s.ep[11] - 8]);
  return { tw, fl, sl, cp, ep8, sp };
}

// ---- Coordinate move tables (built at startup from the move tables above) ----
const TWIST_M = [], FLIP_M = [], SLICE_M = [];
{
  const co = new Array(8), nco = new Array(8), eo = new Array(12), neo = new Array(12);
  const set4 = new Array(4), nset = new Array(4);
  for (let m = 0; m < 18; m++) {
    const mv = MOVES[m];
    const tm = new Uint16Array(2187), fm = new Uint16Array(2048), sm = new Uint16Array(495);
    for (let t = 0; t < 2187; t++) {
      twistDecode(t, co);
      for (let i = 0; i < 8; i++) nco[i] = (co[mv.cp[i]] + mv.co[i]) % 3;
      tm[t] = twistEncode(nco);
    }
    for (let f = 0; f < 2048; f++) {
      flipDecode(f, eo);
      for (let i = 0; i < 12; i++) neo[i] = (eo[mv.ep[i]] + mv.eo[i]) % 2;
      fm[f] = flipEncode(neo);
    }
    for (let s = 0; s < 495; s++) {
      sliceDecode(s, set4);
      const oldSet = new Uint8Array(12);
      for (const p of set4) oldSet[p] = 1;
      let w = 0;
      for (let i = 0; i < 12; i++) if (oldSet[mv.ep[i]]) nset[w++] = i;
      sm[s] = sliceEncode(nset);
    }
    TWIST_M.push(tm); FLIP_M.push(fm); SLICE_M.push(sm);
  }
}
// G1 moves (phase 2): U,U2,U',D,D2,D',R2,L2,F2,B2
const G1 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1_FACE = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];
const CP_M2 = [], EP_M2 = [], SP_M2 = [];
{
  const cp = new Array(8), ncp = new Array(8), e8 = new Array(8), ne8 = new Array(8), sp = new Array(4), nsp = new Array(4);
  for (let g = 0; g < 10; g++) {
    const mv = MOVES[G1[g]];
    const cm = new Uint16Array(40320), em = new Uint16Array(40320), sm = new Uint8Array(24);
    for (let c = 0; c < 40320; c++) {
      permDecode(c, 8, cp);
      for (let i = 0; i < 8; i++) ncp[i] = cp[mv.cp[i]];
      cm[c] = permEncode(ncp);
    }
    for (let e = 0; e < 40320; e++) {
      permDecode(e, 8, e8);
      for (let i = 0; i < 8; i++) ne8[i] = e8[mv.ep[i]];
      em[e] = permEncode(ne8);
    }
    for (let s = 0; s < 24; s++) {
      permDecode(s, 4, sp);
      for (let i = 0; i < 4; i++) nsp[i] = sp[mv.ep[8 + i] - 8];
      sm[s] = permEncode(nsp);
    }
    CP_M2.push(cm); EP_M2.push(em); SP_M2.push(sm);
  }
}

// ---- Pruning tables (BFS from solved over the projected coordinates) ----
function bfsFill(size, stride, moveCount, transA, transB, rootIdx) {
  const dist = new Uint8Array(size);
  dist.fill(255);
  const q = new Int32Array(size);
  let head = 0, tail = 0;
  dist[rootIdx] = 0; q[tail++] = rootIdx;
  while (head < tail) {
    const idx = q[head++];
    const d = dist[idx] + 1;
    const a = (idx / stride) | 0, b = idx - a * stride;
    for (let m = 0; m < moveCount; m++) {
      const ni = transA[m][a] * stride + transB[m][b];
      if (dist[ni] === 255) { dist[ni] = d; q[tail++] = ni; }
    }
  }
  return dist;
}
// Solved slice set {8,9,10,11} encodes to 494, so the phase-1 BFS roots there.
const P1A = bfsFill(2187 * 495, 495, 18, TWIST_M, SLICE_M, 494);
const P1B = bfsFill(2048 * 495, 495, 18, FLIP_M, SLICE_M, 494);
const P2A = bfsFill(40320 * 24, 24, 10, CP_M2, SP_M2, 0);
const P2B = bfsFill(40320 * 24, 24, 10, EP_M2, SP_M2, 0);
function h1(tw, fl, sl) {
  const a = P1A[tw * 495 + sl], b = P1B[fl * 495 + sl];
  return a > b ? a : b;
}
function h2(cp, ep8, sp) {
  const a = P2A[cp * 24 + sp], b = P2B[ep8 * 24 + sp];
  return a > b ? a : b;
}

// ---- Whole-cube rotations (derived from the facelet model; used only via conjugation) ----
const ROT_X = { cp: [4, 5, 1, 0, 7, 6, 2, 3], co: [1, 2, 1, 2, 2, 1, 2, 1], ep: [8, 5, 9, 1, 11, 7, 10, 3, 4, 6, 2, 0], eo: [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0] };
const ROT_Y = { cp: [3, 0, 1, 2, 7, 4, 5, 6], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 7, 4, 5, 6, 11, 8, 9, 10], eo: [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1] };
function stateKey(s) { return s.cp.join('') + '|' + s.co.join('') + '|' + s.ep.join(',') + '|' + s.eo.join(''); }
const ROTATIONS = [];
{
  const ident = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const seen = new Set([stateKey(ident)]);
  const queue = [ident];
  while (queue.length) {
    const r = queue.shift();
    ROTATIONS.push(r);
    for (const g of [ROT_X, ROT_Y]) {
      const n = applyMoveToState(r, g);
      const k = stateKey(n);
      if (!seen.has(k)) { seen.add(k); queue.push(n); }
    }
  }
  // For each rotation R: Rinv, and the move map conj(m) = R^-1 m R as a single face move.
  for (const r of ROTATIONS) {
    r.inv = invertState(r);
    r.conj = [];
    for (let m = 0; m < 18; m++) {
      const c = applyMoveToState(applyMoveToState(r.inv, MOVES[m]), r);
      let found = -1;
      for (let k = 0; k < 18; k++) {
        if (stateKey(c) === stateKey(MOVES[k])) { found = k; break; }
      }
      r.conj.push(found);
    }
  }
}
function conjugateState(s, r) { return applyMoveToState(applyMoveToState(r, s), r.inv); }

let pool = 24000000;
let capLeft = 0, aborted = false;
let rootState = null, rootC = null;
let p2Tries = 0;
const P2_TRY_CAP = 300, P2_NODE_CAP = 15000;
const p1Path = [], p2Path = [];
let foundSol = null;

function nodeCheck() {
  if (--pool <= 0 || --capLeft <= 0) { aborted = true; return false; }
  return true;
}
function faceOk(f, lastFace) {
  if (f === lastFace) return false;
  if (OPP[f] === lastFace && f < lastFace) return false;
  return true;
}
function dfs2(cp, ep8, sp, g, d2, lastFace) {
  if (!nodeCheck()) return false;
  const h = h2(cp, ep8, sp);
  if (g + h > d2) return false;
  if (h === 0) return true;
  if (g === d2) return false;
  const cand = [];
  for (let gi = 0; gi < 10; gi++) {
    const f = G1_FACE[gi];
    if (!faceOk(f, lastFace)) continue;
    const ncp = CP_M2[gi][cp], nep = EP_M2[gi][ep8], nsp = SP_M2[gi][sp];
    const nh = h2(ncp, nep, nsp);
    if (g + 1 + nh > d2) continue;
    cand.push([nh, gi, ncp, nep, nsp]);
  }
  cand.sort((a, b) => a[0] - b[0]);
  for (const c of cand) {
    p2Path.push(c[1]);
    if (dfs2(c[2], c[3], c[4], g + 1, d2, G1_FACE[c[1]])) return true;
    p2Path.pop();
    if (aborted) return false;
  }
  return false;
}
function phase2(cp, ep8, sp, d2max) {
  const h0 = h2(cp, ep8, sp);
  for (let d2 = h0; d2 <= d2max; d2++) {
    p2Path.length = 0;
    const before = pool;
    if (dfs2(cp, ep8, sp, 0, d2, -1)) return p2Path.slice();
    if (aborted) return null;
    if (before - pool > P2_NODE_CAP) return null;
  }
  return null;
}
function dfs1(tw, fl, sl, g, d1, T, lastFace) {
  if (!nodeCheck()) return false;
  const h = h1(tw, fl, sl);
  if (g + h > d1) return false;
  if (h === 0) {
    if (p2Tries++ < P2_TRY_CAP) {
      let st = rootState;
      for (const m of p1Path) st = applyMoveToState(st, MOVES[m]);
      const rc = rootCoords(st);
      const s2 = phase2(rc.cp, rc.ep8, rc.sp, T - g);
      if (s2) { foundSol = p1Path.concat(s2.map(gi => G1[gi])); return true; }
      if (aborted) return false;
    }
    return false; // never search deeper past a G1 state
  } else if (g === d1) return false;
  const cand = [];
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (!faceOk(f, lastFace)) continue;
    const ntw = TWIST_M[m][tw], nfl = FLIP_M[m][fl], nsl = SLICE_M[m][sl];
    const nh = h1(ntw, nfl, nsl);
    if (g + 1 + nh > d1) continue;
    cand.push([nh, m, ntw, nfl, nsl]);
  }
  cand.sort((a, b) => a[0] - b[0]);
  for (const c of cand) {
    p1Path.push(c[1]);
    if (dfs1(c[2], c[3], c[4], g + 1, d1, T, (c[1] / 3) | 0)) return true;
    p1Path.pop();
    if (aborted) return false;
  }
  return false;
}
function findTotal(T, cap) {
  capLeft = cap; aborted = false; p2Tries = 0; foundSol = null;
  const rc = rootC;
  const h0 = h1(rc.tw, rc.fl, rc.sl);
  for (let d1 = h0; d1 <= Math.min(T, 12); d1++) {
    p1Path.length = 0;
    if (dfs1(rc.tw, rc.fl, rc.sl, 0, d1, T, -1)) return foundSol;
    if (aborted) return null;
  }
  return null;
}
function verify(root, moves) {
  let st = root;
  for (const m of moves) st = applyMoveToState(st, MOVES[m]);
  return isSolved(st);
}
function invertMoves(moves) {
  const out = [];
  for (let i = moves.length - 1; i >= 0; i--) {
    const m = moves[i];
    out.push(m - (m % 3) + (2 - (m % 3)));
  }
  return out;
}
function tightenFrom(root, curLen, capPerAttempt) {
  rootState = root; rootC = rootCoords(root);
  let best = null;
  let T = curLen - 1;
  while (T >= 14 && pool > 1000) {
    const s = findTotal(T, capPerAttempt);
    if (s && verify(root, s)) { best = s; T = s.length - 1; }
    else break;
  }
  return best;
}
function solveCube(root, allotment) {
  rootState = root; rootC = rootCoords(root);
  const startPool = pool;
  let best = findTotal(30, Math.floor(allotment * 0.5));
  if (!best && pool > 0) best = findTotal(30, allotment);
  if (!best && pool > 0) best = findTotal(34, Math.floor(allotment * 0.5));
  if (!best) return null;
  let T = best.length - 1;
  while (T >= 14 && pool > 1000) {
    const spent = startPool - pool;
    if (spent >= allotment) break;
    const cap = Math.max(15000, Math.min(Math.floor(pool / 24), allotment - spent));
    const s = findTotal(T, cap);
    if (s && verify(root, s)) { best = s; T = s.length - 1; }
    else break;
  }
  return best;
}

// ---- Main ----
const IN = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const cubes = [];
for (const id of readdirSync(IN).sort()) {
  let txt;
  try { txt = readFileSync(join(IN, id, 'cube.txt'), 'utf8'); } catch { continue; }
  cubes.push({ id, root: parseCube(txt), sol: null });
}
let remaining = cubes.length;
for (const c of cubes) {
  const allot = Math.max(50000, Math.floor(pool / remaining));
  const sol = solveCube(c.root, allot);
  if (sol && verify(c.root, sol)) c.sol = sol;
  remaining--;
}
// Second pass: try the inverse cube for the worst solutions while budget remains.
const worst = cubes.filter(c => c.sol && c.sol.length > 15).sort((a, b) => b.sol.length - a.sol.length);
for (const c of worst) {
  if (pool <= 60000) break;
  const inv = invertState(c.root);
  const s = tightenFrom(inv, c.sol.length, Math.floor(pool / 6));
  if (s) {
    const back = invertMoves(s);
    if (back.length < c.sol.length && verify(c.root, back)) c.sol = back;
  }
}
// Third pass: whole-cube rotations (conjugation) for the worst cubes.
for (const c of cubes.filter(x => x.sol && x.sol.length > 15).sort((a, b) => b.sol.length - a.sol.length)) {
  if (pool <= 200000) break;
  for (let ri = 1; ri < ROTATIONS.length; ri++) {
    if (pool <= 200000) break;
    const r = ROTATIONS[ri];
    const rot = conjugateState(c.root, r);
    const s = tightenFrom(rot, c.sol.length, Math.max(20000, Math.floor(pool / 24)));
    if (s) {
      const back = s.map(m => r.conj[m]);
      if (back.length < c.sol.length && verify(c.root, back)) c.sol = back;
    }
  }
}
for (const c of cubes) {
  mkdirSync(join(OUT, c.id), { recursive: true });
  const text = c.sol ? c.sol.map(m => MOVE_NAMES[m]).join(' ') + '\n' : '\n';
  writeFileSync(join(OUT, c.id, 'solution.txt'), text);
}
