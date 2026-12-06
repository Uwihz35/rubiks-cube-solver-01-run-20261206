// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from scratch
// for rubiks-cube-solver-01-run-20261206. One program answers 10 scrambled cubes in a
// single run, as short as it can in the half-turn metric.
//
// Design (speed first: the previous run of this bounty timed out in grading):
//  - All pruning tables are built at startup from small coordinate move tables
//    (flip/slice, twist/slice, corner-perm/slice-perm, edge-perm/slice-perm).
//  - The search is a deterministic two-phase IDA*: phase 1 reaches the subgroup G1,
//    phase 2 solves inside G1. Total length is tried from short to long, so the
//    first solution found for a cube is (near-)minimal for the work spent.
//  - Every budget is a node count, never the wall clock, so two runs on the same
//    set write byte-identical outputs. No randomness, no network, no clock reads.
//
// Move numbering: m = face*3 + power, faces U R F D L B = 0..5, power 0 = quarter
// turn clockwise, 1 = half turn, 2 = counter-clockwise quarter turn.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { pathToFileURL } from 'node:url';

// ---------------------------------------------------------------------------
// The six quarter turns, as cubie permutations + orientation changes.
// (The task's own cube definition: faces U R F D L B; corners URF UFL ULB UBR
// DFR DLF DBL DRB = 0..7; edges UR UF UL UB DR DF DL DB FR FL BL BR = 0..11.
// Applying a move to a state: newCp[i] = cp[moveCp[i]],
// newCo[i] = (co[moveCp[i]] + moveCo[i]) % 3, likewise for edges mod 2.)
// ---------------------------------------------------------------------------
const BASIC_CP = [
  [3, 0, 1, 2, 4, 5, 6, 7],
  [4, 1, 2, 0, 7, 5, 6, 3],
  [1, 5, 2, 3, 0, 4, 6, 7],
  [0, 1, 2, 3, 5, 6, 7, 4],
  [0, 2, 6, 3, 4, 1, 5, 7],
  [0, 1, 3, 7, 4, 5, 2, 6],
];
const BASIC_CO = [
  [0, 0, 0, 0, 0, 0, 0, 0],
  [2, 0, 0, 1, 1, 0, 0, 2],
  [1, 2, 0, 0, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 2, 0, 0, 2, 1, 0],
  [0, 0, 1, 2, 0, 0, 2, 1],
];
const BASIC_EP = [
  [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11],
  [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0],
  [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11],
  [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11],
  [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11],
  [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7],
];
const BASIC_EO = [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1],
];

// The 18 moves, composed from the quarter turns: move m applies BASIC[m/3]
// exactly (m%3)+1 times to the identity cube.
const MOVE_CP = new Uint8Array(18 * 8);
const MOVE_CO = new Uint8Array(18 * 8);
const MOVE_EP = new Uint8Array(18 * 12);
const MOVE_EO = new Uint8Array(18 * 12);
for (let m = 0; m < 18; m++) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  let cp = [0, 1, 2, 3, 4, 5, 6, 7];
  let co = [0, 0, 0, 0, 0, 0, 0, 0];
  let ep = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let eo = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
  for (let t = 0; t < times; t++) {
    const ncp = new Array(8);
    const nco = new Array(8);
    const nep = new Array(12);
    const neo = new Array(12);
    for (let i = 0; i < 8; i++) {
      ncp[i] = cp[BASIC_CP[f][i]];
      nco[i] = (co[BASIC_CP[f][i]] + BASIC_CO[f][i]) % 3;
    }
    for (let i = 0; i < 12; i++) {
      nep[i] = ep[BASIC_EP[f][i]];
      neo[i] = (eo[BASIC_EP[f][i]] + BASIC_EO[f][i]) % 2;
    }
    cp = ncp; co = nco; ep = nep; eo = neo;
  }
  for (let i = 0; i < 8; i++) { MOVE_CP[m * 8 + i] = cp[i]; MOVE_CO[m * 8 + i] = co[i]; }
  for (let i = 0; i < 12; i++) { MOVE_EP[m * 12 + i] = ep[i]; MOVE_EO[m * 12 + i] = eo[i]; }
}

const FACE_OF = (m) => (m / 3) | 0;
const INV_MOVE = (m) => {
  const f = (m / 3) | 0;
  const p = m % 3;
  return f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
};
const MOVE_NAME = (m) => 'URFDLB'[(m / 3) | 0] + ['', '2', "'"][m % 3];
// Phase-2 moves (the subgroup G1): U U2 U' D D2 D' R2 L2 F2 B2.
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];

// ---------------------------------------------------------------------------
// Facelet string -> cubie state. Facelet order: U R F D L B, 9 each, row by row.
// ---------------------------------------------------------------------------
const FACES = 'URFDLB';
const fidx = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [fidx('U', 9), fidx('R', 1), fidx('F', 3)],
  [fidx('U', 7), fidx('F', 1), fidx('L', 3)],
  [fidx('U', 1), fidx('L', 1), fidx('B', 3)],
  [fidx('U', 3), fidx('B', 1), fidx('R', 3)],
  [fidx('D', 3), fidx('F', 9), fidx('R', 7)],
  [fidx('D', 1), fidx('L', 9), fidx('F', 7)],
  [fidx('D', 7), fidx('B', 9), fidx('L', 7)],
  [fidx('D', 9), fidx('R', 9), fidx('B', 7)],
];
const EDGE_FACELET = [
  [fidx('U', 6), fidx('R', 2)],
  [fidx('U', 8), fidx('F', 2)],
  [fidx('U', 4), fidx('L', 2)],
  [fidx('U', 2), fidx('B', 2)],
  [fidx('D', 6), fidx('R', 8)],
  [fidx('D', 2), fidx('F', 8)],
  [fidx('D', 4), fidx('L', 8)],
  [fidx('D', 8), fidx('B', 8)],
  [fidx('F', 6), fidx('R', 4)],
  [fidx('F', 4), fidx('L', 6)],
  [fidx('B', 6), fidx('L', 4)],
  [fidx('B', 4), fidx('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

export function cubeFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2,
    );
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    cp[i] = j;
    co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

// Apply move m to a cubie state in place (same multiply rule as above).
export function applyMoveToCube(c, m) {
  const ncp = new Array(8);
  const nco = new Array(8);
  const nep = new Array(12);
  const neo = new Array(12);
  for (let i = 0; i < 8; i++) {
    ncp[i] = c.cp[MOVE_CP[m * 8 + i]];
    nco[i] = (c.co[MOVE_CP[m * 8 + i]] + MOVE_CO[m * 8 + i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    nep[i] = c.ep[MOVE_EP[m * 12 + i]];
    neo[i] = (c.eo[MOVE_EP[m * 12 + i]] + MOVE_EO[m * 12 + i]) % 2;
  }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
  return c;
}

export function isSolvedCube(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}

// ---------------------------------------------------------------------------
// Combinatorics: factorials, binomials, Lehmer codes, orientation coordinates.
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM[n] = [];
  for (let k = 0; k <= 12; k++) {
    if (k === 0 || k === n) BINOM[n][k] = 1;
    else if (k > n) BINOM[n][k] = 0;
    else BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k];
  }
}

export function permToIndex(a, n) {
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    idx += smaller * FACT[n - 1 - i];
  }
  return idx;
}

export function indexToPerm(idx, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (idx / f) | 0;
    idx -= q * f;
    out[i] = avail[q];
    avail.splice(q, 1);
  }
  return out;
}

// Corner twist: base-3 over the first 7 corners (0..2186).
export function twistOf(co) {
  let t = 0;
  for (let i = 6; i >= 0; i--) t = t * 3 + co[i];
  return t;
}
export function twistToCo(t, co) {
  let sum = 0;
  for (let i = 0; i < 7; i++) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
// Edge flip: base-2 over the first 11 edges (0..2047).
export function flipOf(eo) {
  let f = 0;
  for (let i = 10; i >= 0; i--) f = f * 2 + eo[i];
  return f;
}
export function flipToEo(f, eo) {
  let sum = 0;
  for (let i = 0; i < 11; i++) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// E-slice positions: which 4 of the 12 edge slots hold an E-slice edge (8..11).
// Index = C(p0,1)+C(p1,2)+C(p2,3)+C(p3,4) over sorted positions p0<p1<p2<p3;
// the solved cube (E edges at slots 8,9,10,11) is index 494.
export const SLICE_SOLVED = 494;
export function sliceOf(ep) {
  let idx = 0;
  let k = 1;
  for (let i = 0; i < 12; i++) {
    if (ep[i] >= 8) { idx += BINOM[i][k]; k++; }
  }
  return idx;
}
export function sliceToPositions(idx, pos) {
  let k = 4;
  let rem = idx;
  let p = 11;
  while (k >= 1) {
    while (BINOM[p][k] > rem) p--;
    pos[k - 1] = p;
    rem -= BINOM[p][k];
    p--;
    k--;
  }
  return pos;
}

// ---------------------------------------------------------------------------
// Coordinate move tables, built once at startup from the move tables above.
// ---------------------------------------------------------------------------
function buildCoordMoveTables() {
  const flipMove = new Uint16Array(2048 * 18);
  const twistMove = new Uint16Array(2187 * 18);
  const sliceMove = new Uint16Array(495 * 18);
  const cpMove = new Uint16Array(40320 * 18);
  const epUdMove = new Uint16Array(40320 * 10); // phase 2 only: 10 G1 moves
  const spMove = new Uint16Array(24 * 10); // phase 2 only

  const co = new Array(8);
  const eo = new Array(12);
  const ep = new Array(12);
  const cp = new Array(8);
  const pos = new Array(4);
  const tmp = new Array(12);

  for (let idx = 0; idx < 2048; idx++) {
    flipToEo(idx, eo);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 12; i++) tmp[i] = (eo[MOVE_EP[m * 12 + i]] + MOVE_EO[m * 12 + i]) % 2;
      flipMove[idx * 18 + m] = flipOf(tmp);
    }
  }
  for (let idx = 0; idx < 2187; idx++) {
    twistToCo(idx, co);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 8; i++) tmp[i] = (co[MOVE_CP[m * 8 + i]] + MOVE_CO[m * 8 + i]) % 3;
      twistMove[idx * 18 + m] = twistOf(tmp);
    }
  }
  for (let idx = 0; idx < 495; idx++) {
    sliceToPositions(idx, pos);
    for (let i = 0; i < 12; i++) ep[i] = -1;
    for (let k = 0; k < 4; k++) ep[pos[k]] = 8 + k;
    let n = 0;
    for (let i = 0; i < 12; i++) if (ep[i] < 0) ep[i] = n++;
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 12; i++) tmp[i] = ep[MOVE_EP[m * 12 + i]];
      sliceMove[idx * 18 + m] = sliceOf(tmp);
    }
  }
  for (let idx = 0; idx < 40320; idx++) {
    indexToPerm(idx, 8, cp);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 8; i++) tmp[i] = cp[MOVE_CP[m * 8 + i]];
      cpMove[idx * 18 + m] = permToIndex(tmp, 8);
    }
  }
  // Phase-2 edge table: the 8 U/D edges permute among slots 0..7 under G1 moves.
  for (let idx = 0; idx < 40320; idx++) {
    indexToPerm(idx, 8, cp);
    for (let k = 0; k < 10; k++) {
      const m = P2_MOVES[k];
      for (let i = 0; i < 8; i++) tmp[i] = cp[MOVE_EP[m * 12 + i]];
      epUdMove[idx * 10 + k] = permToIndex(tmp, 8);
    }
  }
  // Phase-2 slice-permutation table: the 4 E edges permute among slots 8..11.
  for (let idx = 0; idx < 24; idx++) {
    indexToPerm(idx, 4, cp);
    for (let k = 0; k < 10; k++) {
      const m = P2_MOVES[k];
      for (let i = 0; i < 4; i++) tmp[i] = cp[MOVE_EP[m * 12 + 8 + i] - 8];
      spMove[idx * 10 + k] = permToIndex(tmp, 4);
    }
  }
  return { flipMove, twistMove, sliceMove, cpMove, epUdMove, spMove };
}

// Breadth-first pruning table: state count `size`, moves given by `next(state, m)`,
// distances measured from `start` (the solved state's index in this projection).
// Returns Uint8Array of exact depths (255 = unreachable, never happens here).
function buildPruning(size, moveCount, next, start) {
  const table = new Uint8Array(size);
  table.fill(255);
  const queue = new Int32Array(size);
  table[start] = 0;
  queue[0] = start;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = table[s] + 1;
    for (let m = 0; m < moveCount; m++) {
      const ns = next(s, m);
      if (table[ns] === 255) {
        table[ns] = d;
        queue[tail++] = ns;
      }
    }
  }
  return table;
}

let TABLES = null;
function tables() {
  if (TABLES) return TABLES;
  const cm = buildCoordMoveTables();
  const { flipMove, twistMove, sliceMove, cpMove, epUdMove, spMove } = cm;
  // Phase 1: (flip, slice) and (twist, slice), all 18 moves. The solved state
  // of these projections is (0, SLICE_SOLVED), i.e. index SLICE_SOLVED.
  const flipSlice = buildPruning(2048 * 495, 18, (s, m) => {
    const fl = (s / 495) | 0;
    const sl = s % 495;
    return flipMove[fl * 18 + m] * 495 + sliceMove[sl * 18 + m];
  }, SLICE_SOLVED);
  const twistSlice = buildPruning(2187 * 495, 18, (s, m) => {
    const tw = (s / 495) | 0;
    const sl = s % 495;
    return twistMove[tw * 18 + m] * 495 + sliceMove[sl * 18 + m];
  }, SLICE_SOLVED);
  // Phase 2: (corner perm, slice perm) and (UD edge perm, slice perm), G1 moves.
  const cpSlice = buildPruning(40320 * 24, 10, (s, k) => {
    const c = (s / 24) | 0;
    const sp = s % 24;
    return cpMove[c * 18 + P2_MOVES[k]] * 24 + spMove[sp * 10 + k];
  }, 0);
  const epSlice = buildPruning(40320 * 24, 10, (s, k) => {
    const e = (s / 24) | 0;
    const sp = s % 24;
    return epUdMove[e * 10 + k] * 24 + spMove[sp * 10 + k];
  }, 0);
  TABLES = { ...cm, flipSlice, twistSlice, cpSlice, epSlice };
  return TABLES;
}

// ---------------------------------------------------------------------------
// Search. All budgets are node counts (deterministic). `aborted` is set when a
// call runs out of its node budget; the caller then stops shortening and keeps
// the best solution found so far.
// ---------------------------------------------------------------------------
let nodes = 0;
let nodeLimit = 0;
let aborted = false;

// Skip a move that would repeat the previous face, or that commutes with the
// previous move in the non-canonical order (U after D, R after L, F after B).
function skipMove(m, lastFace) {
  if (lastFace < 0) return false;
  const f = FACE_OF(m);
  if (f === lastFace) return true;
  const o = f < 3 ? f + 3 : f - 3;
  return o === lastFace && f < lastFace;
}

function phase2Heuristic(t, cp, ep, sp) {
  const a = t.cpSlice[cp * 24 + sp];
  const b = t.epSlice[ep * 24 + sp];
  return a > b ? a : b;
}

// Per-depth candidate scratch (phase-2 depth <= 30, phase-1 depth <= 12), so the
// move-ordering below allocates nothing while the search runs.
const P2_H = [];
const P2_K = [];
const P2_NCP = [];
const P2_NEP = [];
const P2_NSP = [];
for (let d = 0; d <= 30; d++) {
  P2_H.push(new Int32Array(10));
  P2_K.push(new Int32Array(10));
  P2_NCP.push(new Int32Array(10));
  P2_NEP.push(new Int32Array(10));
  P2_NSP.push(new Int32Array(10));
}
const P1_H = [];
const P1_M = [];
const P1_NF = [];
const P1_NT = [];
const P1_NS = [];
const P1_NCP = [];
for (let d = 0; d <= 12; d++) {
  P1_H.push(new Int32Array(18));
  P1_M.push(new Int32Array(18));
  P1_NF.push(new Int32Array(18));
  P1_NT.push(new Int32Array(18));
  P1_NS.push(new Int32Array(18));
  P1_NCP.push(new Int32Array(18));
}

// Depth-limited DFS inside G1. `path` collects move numbers on success.
// Candidate moves are tried in order of increasing remaining heuristic, which
// steers the dive toward the solved state instead of a fixed move order.
function phase2DFS(t, cp, ep, sp, depth, maxDepth, lastFace, path) {
  if (aborted) return false;
  if (nodes >= nodeLimit) { aborted = true; return false; }
  nodes++;
  if (depth + phase2Heuristic(t, cp, ep, sp) > maxDepth) return false;
  if (depth === maxDepth) return cp === 0 && ep === 0 && sp === 0;
  const hs = P2_H[depth];
  const ks = P2_K[depth];
  const ncps = P2_NCP[depth];
  const neps = P2_NEP[depth];
  const nsps = P2_NSP[depth];
  let n = 0;
  for (let k = 0; k < 10; k++) {
    const m = P2_MOVES[k];
    if (skipMove(m, lastFace)) continue;
    const ncp = t.cpMove[cp * 18 + m];
    const nep = t.epUdMove[ep * 10 + k];
    const nsp = t.spMove[sp * 10 + k];
    const nh = phase2Heuristic(t, ncp, nep, nsp);
    if (depth + 1 + nh > maxDepth) continue;
    hs[n] = nh;
    ks[n] = k;
    ncps[n] = ncp;
    neps[n] = nep;
    nsps[n] = nsp;
    n++;
  }
  let picked = 0;
  for (let p = 0; p < n; p++) {
    let bi = -1;
    let bh = 32767;
    let bk = 99;
    for (let i = 0; i < n; i++) {
      if (picked & (1 << i)) continue;
      if (hs[i] < bh || (hs[i] === bh && ks[i] < bk)) { bi = i; bh = hs[i]; bk = ks[i]; }
    }
    picked |= 1 << bi;
    const k = ks[bi];
    const m = P2_MOVES[k];
    path.push(m);
    if (
      phase2DFS(
        t,
        ncps[bi],
        neps[bi],
        nsps[bi],
        depth + 1,
        maxDepth,
        FACE_OF(m),
        path,
      )
    ) return true;
    path.pop();
    if (aborted) return false;
  }
  return false;
}

// One scratch edge array per phase-1 depth level (0..12), so no allocation or
// copying while the search runs.
const EP_STACK = [];
for (let d = 0; d <= 12; d++) EP_STACK.push(new Int8Array(12));

// Depth-limited DFS to G1; at every G1 node it tries phase 2 within the total.
// Returns the full move list (phase 1 + phase 2) or null.
function phase1DFS(t, flip, twist, slice, cp, epArr, depth, maxD1, total, lastFace, path) {
  if (aborted) return null;
  if (nodes >= nodeLimit) { aborted = true; return null; }
  nodes++;
  const h1a = t.flipSlice[flip * 495 + slice];
  const h1b = t.twistSlice[twist * 495 + slice];
  const h1 = h1a > h1b ? h1a : h1b;
  if (depth + h1 > maxD1 || depth + h1 > total) return null;
  if (flip === 0 && twist === 0 && slice === SLICE_SOLVED) {
    const epUD = permToIndex(epArr, 8);
    const spArr = [epArr[8] - 8, epArr[9] - 8, epArr[10] - 8, epArr[11] - 8];
    const sp = permToIndex(spArr, 4);
    if (depth + phase2Heuristic(t, cp, epUD, sp) <= total) {
      const p2 = [];
      if (phase2DFS(t, cp, epUD, sp, 0, total - depth, -1, p2)) {
        return path.concat(p2);
      }
      if (aborted) return null;
    }
  }
  if (depth === maxD1) return null;
  // Order the next moves by increasing remaining phase-1 heuristic, so the
  // dive heads for G1 instead of following a fixed move order.
  const hs = P1_H[depth];
  const ms = P1_M[depth];
  const nfs = P1_NF[depth];
  const nts = P1_NT[depth];
  const nss = P1_NS[depth];
  const ncps = P1_NCP[depth];
  let n = 0;
  for (let m = 0; m < 18; m++) {
    if (skipMove(m, lastFace)) continue;
    const nf = t.flipMove[flip * 18 + m];
    const nt = t.twistMove[twist * 18 + m];
    const ns = t.sliceMove[slice * 18 + m];
    const a = t.flipSlice[nf * 495 + ns];
    const b = t.twistSlice[nt * 495 + ns];
    const nh = a > b ? a : b;
    if (depth + 1 + nh > maxD1 || depth + 1 + nh > total) continue;
    hs[n] = nh;
    ms[n] = m;
    nfs[n] = nf;
    nts[n] = nt;
    nss[n] = ns;
    ncps[n] = t.cpMove[cp * 18 + m];
    n++;
  }
  const nextEp = EP_STACK[depth + 1];
  let picked = 0;
  for (let p = 0; p < n; p++) {
    let bi = -1;
    let bh = 32767;
    let bm = 99;
    for (let i = 0; i < n; i++) {
      if (picked & (1 << i)) continue;
      if (hs[i] < bh || (hs[i] === bh && ms[i] < bm)) { bi = i; bh = hs[i]; bm = ms[i]; }
    }
    picked |= 1 << bi;
    const m = ms[bi];
    for (let i = 0; i < 12; i++) nextEp[i] = epArr[MOVE_EP[m * 12 + i]];
    path.push(m);
    const sol = phase1DFS(
      t,
      nfs[bi],
      nts[bi],
      nss[bi],
      ncps[bi],
      nextEp,
      depth + 1,
      maxD1,
      total,
      FACE_OF(m),
      path,
    );
    path.pop();
    if (sol !== null) return sol;
    if (aborted) return null;
  }
  return null;
}

// Try to solve one cube with solutions of exactly at most `total` moves.
// Returns { sol, aborted, nodes }.
function findWithTotal(t, cube, total, budget) {
  nodes = 0;
  nodeLimit = budget;
  aborted = false;
  for (let i = 0; i < 12; i++) EP_STACK[0][i] = cube.ep[i];
  const sol = phase1DFS(
    t,
    flipOf(cube.eo),
    twistOf(cube.co),
    sliceOf(cube.ep),
    permToIndex(cube.cp, 8),
    EP_STACK[0],
    0,
    total < 12 ? total : 12,
    total,
    -1,
    [],
  );
  return { sol, aborted, nodes };
}

function verifySolution(cube, sol) {
  const c = { cp: cube.cp.slice(), co: cube.co.slice(), ep: cube.ep.slice(), eo: cube.eo.slice() };
  for (const m of sol) applyMoveToCube(c, m);
  return isSolvedCube(c);
}

// ---------------------------------------------------------------------------
// Driver: per-cube node budget drawn from one deterministic pool shared by the
// whole set, with unspent budget rolling over to later cubes.
// ---------------------------------------------------------------------------
const TOTAL_NODE_POOL = 30000000;
let pool = TOTAL_NODE_POOL;

function solveCube(t, cube, cubesLeft) {
  let share = (pool / cubesLeft) | 0;
  let spent = 0;
  let best = null;
  let bestLen = 99;

  const attempt = (total, cap) => {
    const allowed = cap < share - spent ? cap : share - spent;
    if (allowed <= 0) return null;
    const r = findWithTotal(t, cube, total, allowed);
    spent += r.nodes;
    if (r.aborted) return null;
    if (r.sol !== null && verifySolution(cube, r.sol)) return r.sol;
    return null;
  };

  // Anchor first: a solution at 22 moves is cheap and near-certain, so the
  // cube is never left unanswered while shorter totals are chased.
  best = attempt(22, 2000000);
  if (best !== null) bestLen = best.length;
  // Insurance: wider totals if the anchor found nothing (near-impossible, but
  // a cube left unanswered loses the gate, so never give up early).
  for (const total of [24, 26, 30]) {
    if (best !== null) break;
    best = attempt(total, 4000000);
    if (best !== null) bestLen = best.length;
  }
  // Shorten one move at a time while this cube's share lasts. A failed
  // attempt means no shorter two-phase solution is reachable in budget, so
  // stop: the next total down is only harder.
  let guard = 0;
  while (best !== null && bestLen > 17 && guard < 6) {
    guard++;
    const shorter = attempt(bestLen - 1, 6000000);
    if (shorter === null) break;
    best = shorter;
    bestLen = best.length;
  }
  pool -= spent;
  return best;
}

// ---------------------------------------------------------------------------
// Entry point: read every instance under the input dir, write solution.txt
// under the output dir. A cube that could not be solved (should not happen)
// still gets a file, so the format gate is never failed on a missing answer.
// ---------------------------------------------------------------------------
function main() {
  const t = tables();
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const n = ids.length;
  for (let k = 0; k < n; k++) {
    const id = ids[k];
    const facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
    const cube = cubeFromFacelets(facelets);
    let moves = [];
    if (cube !== null) {
      const sol = solveCube(t, cube, n - k);
      if (sol !== null) moves = sol;
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), moves.map(MOVE_NAME).join(' ') + '\n');
  }
}

const isEntryPoint =
  process.argv[1] !== undefined &&
  import.meta.url === pathToFileURL(process.argv[1]).href;
if (isEntryPoint) main();

export { tables, findWithTotal, solveCube, verifySolution, MOVE_NAME, P2_MOVES };
export function poolLeft() { return pool; }
