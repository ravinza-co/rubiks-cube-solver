// Rubik's Cube solver: Kociemba two-phase search with branch-and-bound improvement.
// Reads /input/<id>/cube.txt (54-letter Kociemba facelet string) and writes
// /output/<id>/solution.txt (whitespace-separated HTM moves) for every instance.
// Deterministic by construction: every search budget is a node count, never the
// wall clock, so two executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync, statSync } from 'node:fs';
import { join } from 'node:path';

// ---------------- cubie model ----------------
// Corners URF UFL ULB UBR DFR DLF DBL DRB (0..7), edges UR UF UL UB DR DF DL DB FR FL BL BR (0..11).
// A move is face*3+power, faces U R F D L B, power 0 = clockwise quarter, 1 = half, 2 = counter-clockwise.
const FACES = 'URFDLB';
// The six clockwise quarter turns as cubie permutations + orientation deltas.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
// MOVE[m]: the 18 moves as cubies (composed from BASIC).
const MOVE = [];
{
  const compose = (a, b) => { // cube a, then move b
    const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
    for (let to = 0; to < 8; to++) { const f = b.cp[to]; cp[to] = a.cp[f]; co[to] = (a.co[f] + b.co[to]) % 3; }
    for (let to = 0; to < 12; to++) { const f = b.ep[to]; ep[to] = a.ep[f]; eo[to] = (a.eo[f] + b.eo[to]) % 2; }
    return { cp, co, ep, eo };
  };
  const id = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  for (let face = 0; face < 6; face++) {
    let c = id;
    for (let p = 0; p < 3; p++) { c = compose(c, BASIC[face]); MOVE.push(c); }
  }
}
const PHASE2_MOVES = [0, 1, 2, 9, 10, 11, 4, 7, 13, 16]; // U U2 U' D D2 D' R2 F2 L2 B2

function applyMoveCubie(c, m) {
  const b = MOVE[m];
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let to = 0; to < 8; to++) { const f = b.cp[to]; cp[to] = c.cp[f]; co[to] = (c.co[f] + b.co[to]) % 3; }
  for (let to = 0; to < 12; to++) { const f = b.ep[to]; ep[to] = c.ep[f]; eo[to] = (c.eo[f] + b.eo[to]) % 2; }
  return { cp, co, ep, eo };
}
function isSolvedCubie(c) {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
function inverseCubie(c) {
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[c.cp[i]] = i; co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[c.ep[i]] = i; eo[c.ep[i]] = c.eo[i]; }
  return { cp, co, ep, eo };
}
function permParity(p) {
  let par = 0;
  for (let i = 0; i < p.length; i++) for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) par ^= 1;
  return par;
}
function isReachable(c) {
  let ts = 0, fs = 0;
  for (let i = 0; i < 8; i++) ts += c.co[i];
  for (let i = 0; i < 12; i++) fs += c.eo[i];
  return ts % 3 === 0 && fs % 2 === 0 && permParity(c.cp) === permParity(c.ep);
}

// ---------------- facelets <-> cubie ----------------
// Facelet index = 9*face + n (n = 0..8 row-major as the face is seen from outside).
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function cubieFromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8), co = new Array(8), ep = new Array(12), eo = new Array(12);
  const seenC = new Set(), seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c0 = s[CORNER_FACELET[i][ori]], c1 = s[CORNER_FACELET[i][(ori + 1) % 3]], c2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CORNER_COLOR[k][0] === c0 && CORNER_COLOR[k][1] === c1 && CORNER_COLOR[k][2] === c2) { j = k; break; }
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); cp[i] = j; co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]], b = s[EDGE_FACELET[i][1]];
    let j = -1, o = 0;
    for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === a && EDGE_COLOR[k][1] === b) { j = k; break; }
    if (j < 0) { for (let k = 0; k < 12; k++) if (EDGE_COLOR[k][0] === b && EDGE_COLOR[k][1] === a) { j = k; o = 1; break; } }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); ep[i] = j; eo[i] = o;
  }
  return { cp, co, ep, eo };
}
function faceletsFromCubie(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ---------------- coordinates ----------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const BINOM = [];
for (let n = 0; n < 13; n++) { BINOM.push(new Array(13).fill(0)); for (let k = 0; k <= n; k++) BINOM[n][k] = (k === 0 || k === n) ? 1 : BINOM[n - 1][k - 1] + BINOM[n - 1][k]; }

function twistOf(co) { let t = 0; for (let i = 6; i >= 0; i--) t = t * 3 + co[i]; return t; }
function flipOf(eo) { let f = 0; for (let i = 10; i >= 0; i--) f = f * 2 + eo[i]; return f; }
function sliceOf(ep) {
  let s = 0, k = 0;
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) { k++; s += BINOM[i][k]; }
  return s;
}
const POPCOUNT = new Uint8Array(256);
for (let i = 1; i < 256; i++) POPCOUNT[i] = POPCOUNT[i >> 1] + (i & 1);
function permRank(p) { // Lehmer rank of a permutation of 0..n-1 (n <= 8), bitmask form
  let r = 0, used = 0;
  const n = p.length;
  for (let i = 0; i < n; i++) {
    const v = p[i];
    const smallerUnused = POPCOUNT[((1 << v) - 1) & ~used & 255];
    r += smallerUnused * FACT[n - 1 - i];
    used |= 1 << v;
  }
  return r;
}
function permUnrank(r, n) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const idx = Math.floor(r / f); r -= idx * f; p[i] = avail.splice(idx, 1)[0]; }
  return p;
}
function cornerPermOf(cp) { return permRank(cp); }
function udEdgePermOf(ep) { return permRank(ep.slice(0, 8)); }
function slicePermOf(ep) { return permRank([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8]); }

// ---------------- move + pruning tables (generated at startup) ----------------
const twistMove = new Uint16Array(2187 * 18);
const flipMove = new Uint16Array(2048 * 18);
const sliceMove = new Uint16Array(495 * 18);
const cornerMove = new Uint16Array(40320 * 18);
const udEdgeMove = new Uint16Array(40320 * 18); // phase-2 moves only
const slicePermMove = new Uint16Array(24 * 18); // phase-2 moves only
const twistSlicePrune = new Uint8Array(2187 * 495);
const flipSlicePrune = new Uint8Array(2048 * 495);
const cornerSlicePrune = new Uint8Array(40320 * 24);
const udEdgeSlicePrune = new Uint8Array(40320 * 24);
// Projections for the optimal segment search: corner-permutation distance
// and joint twist/flip distance (both admissible full-cube lower bounds).
const cornerDist = new Uint8Array(40320);
const twistFlipPrune = new Uint8Array(2187 * 2048);
const ZERO_MOVE = new Uint16Array(18);

function buildMoveTables() {
  // twist / flip
  for (let t = 0; t < 2187; t++) {
    const co = new Array(8); let x = t, sum = 0;
    for (let i = 0; i < 7; i++) { co[i] = x % 3; sum += co[i]; x = (x / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const b = MOVE[m]; const nco = new Array(8);
      for (let to = 0; to < 8; to++) nco[to] = (co[b.cp[to]] + b.co[to]) % 3;
      twistMove[t * 18 + m] = twistOf(nco);
    }
  }
  for (let f = 0; f < 2048; f++) {
    const eo = new Array(12); let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (f >> i) & 1; sum += eo[i]; }
    eo[11] = sum % 2;
    for (let m = 0; m < 18; m++) {
      const b = MOVE[m]; const neo = new Array(12);
      for (let to = 0; to < 12; to++) neo[to] = eo[b.ep[to]] ^ b.eo[to];
      flipMove[f * 18 + m] = flipOf(neo);
    }
  }
  // slice (representative: slice edges 8..11 at the combination's positions, UD edges elsewhere in order)
  for (let s = 0; s < 495; s++) {
    const pos = []; let rem = s;
    for (let k = 4; k >= 1; k--) { let p = k - 1; while (BINOM[p + 1][k] <= rem) p++; pos.unshift(p); rem -= BINOM[p][k]; }
    const ep = new Array(12); let u = 0;
    for (let i = 0; i < 12; i++) ep[i] = pos.includes(i) ? 8 + pos.indexOf(i) : u++;
    for (let m = 0; m < 18; m++) {
      const b = MOVE[m]; const nep = new Array(12);
      for (let to = 0; to < 12; to++) nep[to] = ep[b.ep[to]];
      sliceMove[s * 18 + m] = sliceOf(nep);
    }
  }
  // corner permutation (all moves) and UD-edge / slice permutations (phase-2 moves)
  for (let r = 0; r < 40320; r++) {
    const cp = permUnrank(r, 8);
    for (let m = 0; m < 18; m++) {
      const b = MOVE[m]; const ncp = new Array(8);
      for (let to = 0; to < 8; to++) ncp[to] = cp[b.cp[to]];
      cornerMove[r * 18 + m] = permRank(ncp);
    }
    const udep = permUnrank(r, 8);
    for (const m of PHASE2_MOVES) {
      const b = MOVE[m]; const nep = new Array(8);
      for (let to = 0; to < 8; to++) nep[to] = udep[b.ep[to]];
      udEdgeMove[r * 18 + m] = permRank(nep);
    }
  }
  for (let r = 0; r < 24; r++) {
    const sp = permUnrank(r, 4);
    for (const m of PHASE2_MOVES) {
      const b = MOVE[m]; const nsp = new Array(4);
      for (let to = 8; to < 12; to++) nsp[to - 8] = sp[b.ep[to] - 8];
      slicePermMove[r * 18 + m] = permRank(nsp);
    }
  }
}

function buildPruning(table, sizeA, sizeB, startA, startB, moveA, moveB, moves) {
  table.fill(255);
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  const start = startA * sizeB + startB;
  table[start] = 0;
  queue[tail++] = start;
  while (head < tail) {
    const idx = queue[head++];
    const depth = table[idx] + 1;
    const a = (idx / sizeB) | 0, b = idx % sizeB;
    const aBase = a * 18, bBase = b * 18;
    for (const m of moves) {
      const nidx = moveA[aBase + m] * sizeB + moveB[bBase + m];
      if (table[nidx] === 255) { table[nidx] = depth; queue[tail++] = nidx; }
    }
  }
}
const ALL_MOVES = []; for (let m = 0; m < 18; m++) ALL_MOVES.push(m);
function buildTables() {
  buildMoveTables();
  buildPruning(twistSlicePrune, 2187, 495, 0, 494, twistMove, sliceMove, ALL_MOVES);
  buildPruning(flipSlicePrune, 2048, 495, 0, 494, flipMove, sliceMove, ALL_MOVES);
  buildPruning(cornerSlicePrune, 40320, 24, 0, 0, cornerMove, slicePermMove, PHASE2_MOVES);
  buildPruning(udEdgeSlicePrune, 40320, 24, 0, 0, udEdgeMove, slicePermMove, PHASE2_MOVES);
  buildPruning(cornerDist, 40320, 1, 0, 0, cornerMove, ZERO_MOVE, ALL_MOVES);
  buildPruning(twistFlipPrune, 2187, 2048, 0, 0, twistMove, flipMove, ALL_MOVES);
}

// ---------------- whole-cube rotations (axis variants) ----------------
// Facelet geometry: each facelet has a 3D cubie position and an outward normal.
// A rotation permutes facelets by rotating positions and normals; face f maps to
// the face whose normal is the rotated normal of f.
const FACE_NORMAL = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]]; // U R F D L B
const CORNER_POS = [[1, 1, 1], [-1, 1, 1], [-1, 1, -1], [1, 1, -1], [1, -1, 1], [-1, -1, 1], [-1, -1, -1], [1, -1, -1]];
const EDGE_POS = [[1, 1, 0], [0, 1, 1], [-1, 1, 0], [0, 1, -1], [1, -1, 0], [0, -1, 1], [-1, -1, 0], [0, -1, -1], [1, 0, 1], [-1, 0, 1], [-1, 0, -1], [1, 0, -1]];
function faceOfNormal(n) {
  for (let f = 0; f < 6; f++) if (FACE_NORMAL[f][0] === n[0] && FACE_NORMAL[f][1] === n[1] && FACE_NORMAL[f][2] === n[2]) return f;
  return -1;
}
// Build the facelet permutation + face map for a rotation given as a 3x3 signed permutation matrix (rows).
function rotationPerm(R) {
  const rot = (v) => [R[0][0] * v[0] + R[0][1] * v[1] + R[0][2] * v[2], R[1][0] * v[0] + R[1][1] * v[1] + R[1][2] * v[2], R[2][0] * v[0] + R[2][1] * v[1] + R[2][2] * v[2]];
  const faceMap = FACE_NORMAL.map((n) => faceOfNormal(rot(n))); // face f -> faceMap[f]
  // facelet (position, normal) -> facelet index
  const indexOf = (pos, nrm) => {
    const f = faceOfNormal(nrm);
    const isCorner = pos[0] !== 0 && pos[1] !== 0 && pos[2] !== 0;
    if (isCorner) {
      for (let i = 0; i < 8; i++) if (CORNER_POS[i][0] === pos[0] && CORNER_POS[i][1] === pos[1] && CORNER_POS[i][2] === pos[2])
        for (let n = 0; n < 3; n++) if (((CORNER_FACELET[i][n] / 9) | 0) === f) return CORNER_FACELET[i][n];
    } else {
      for (let i = 0; i < 12; i++) if (EDGE_POS[i][0] === pos[0] && EDGE_POS[i][1] === pos[1] && EDGE_POS[i][2] === pos[2])
        for (let n = 0; n < 2; n++) if (((EDGE_FACELET[i][n] / 9) | 0) === f) return EDGE_FACELET[i][n];
    }
    return 9 * f + 4; // centre
  };
  const perm = new Array(54);
  for (let f = 0; f < 6; f++) perm[9 * f + 4] = 9 * faceMap[f] + 4;
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) {
    const idx = CORNER_FACELET[i][n];
    perm[idx] = indexOf(rot(CORNER_POS[i]), rot(FACE_NORMAL[(idx / 9) | 0]));
  }
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) {
    const idx = EDGE_FACELET[i][n];
    perm[idx] = indexOf(rot(EDGE_POS[i]), rot(FACE_NORMAL[(idx / 9) | 0]));
  }
  return { perm, faceMap };
}
// perm[i] = where facelet i moves to. Rotated string: out[perm[i]] = s[i].
// All 24 rotations: signed permutation matrices with determinant +1.
const ROTATIONS = [];
{
  const perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
  const permSign = (p) => { let s = 1; for (let i = 0; i < 3; i++) for (let j = i + 1; j < 3; j++) if (p[j] < p[i]) s = -s; return s; };
  for (const p of perms) for (let mask = 0; mask < 8; mask++) {
    const signs = [mask & 1 ? -1 : 1, mask & 2 ? -1 : 1, mask & 4 ? -1 : 1];
    if (permSign(p) * signs[0] * signs[1] * signs[2] !== 1) continue;
    const R = [[0, 0, 0], [0, 0, 0], [0, 0, 0]];
    for (let row = 0; row < 3; row++) R[row][p[row]] = signs[row];
    ROTATIONS.push(rotationPerm(R));
  }
  // identity first
  ROTATIONS.sort((a, b) => (a.faceMap.join() === '0,1,2,3,4,5' ? -1 : b.faceMap.join() === '0,1,2,3,4,5' ? 1 : 0));
}
function rotateFacelets(s, rot) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[rot.perm[i]] = s[i];
  return out.join('');
}

// ---------------- search ----------------
const budget = { used: 0, limit: 0 };
const axisOf = (face) => face % 3;
function moveAllowed(face, prevFace) {
  if (prevFace < 0) return true;
  if (face === prevFace) return false;
  if (axisOf(face) === axisOf(prevFace) && face < prevFace) return false;
  return true;
}
function h1(twist, flip, slice) {
  const a = twistSlicePrune[twist * 495 + slice];
  const b = flipSlicePrune[flip * 495 + slice];
  return Math.max(a === 255 ? 0 : a, b === 255 ? 0 : b);
}
function h2(cp, udep, slp) {
  const a = cornerSlicePrune[cp * 24 + slp];
  const b = udEdgeSlicePrune[udep * 24 + slp];
  return Math.max(a === 255 ? 0 : a, b === 255 ? 0 : b);
}

// Phase 2: bounded DFS, children ordered by heuristic, transposition table
// (a state revisited at a greater-or-equal depth cannot lead anywhere new).
// Returns a move array of length <= bound, or null. state.aborted is set when
// a node cap stopped the search (a null result then proves nothing).
const P2_CHILD_M = new Int32Array(24 * 10);
const P2_CHILD_CP = new Int32Array(24 * 10);
const P2_CHILD_UD = new Int32Array(24 * 10);
const P2_CHILD_SL = new Int32Array(24 * 10);
const P2_CHILD_H = new Int32Array(24 * 10);
const TT_SIZE = 1 << 20;
const TT_KEY = new Float64Array(TT_SIZE);
const TT_DEPTH = new Int16Array(TT_SIZE);
const TT_GEN = new Int32Array(TT_SIZE);
let ttGen = 0;
function phase2Search(cp, udep, slp, bound, prevFace, nodeCap, state) {
  const path = [];
  let found = null;
  let nodes = 0;
  const gen = ++ttGen;
  const cP = cornerSlicePrune, uP = udEdgeSlicePrune, cM = cornerMove, uM = udEdgeMove, sM = slicePermMove;
  function dfs(cp, udep, slp, depth, prevFace) {
    if (found) return;
    if (cp === 0 && udep === 0 && slp === 0) { found = path.slice(); return; }
    const a = cP[cp * 24 + slp], b = uP[udep * 24 + slp];
    const h = a > b ? a : b;
    if (depth + h > bound) return;
    if (++nodes > nodeCap || ++budget.used > budget.limit) { state.aborted = true; return; }
    const key = ((cp * 40320 + udep) * 24 + slp) * 7 + prevFace + 1;
    const slot = (Math.imul(key % 4294967296, 2654435761) >>> 0) & (TT_SIZE - 1);
    if (TT_GEN[slot] === gen && TT_KEY[slot] === key && TT_DEPTH[slot] <= depth) return;
    TT_GEN[slot] = gen; TT_KEY[slot] = key; TT_DEPTH[slot] = depth;
    const base = depth * 10;
    let n = 0;
    for (const m of PHASE2_MOVES) {
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      const ncp = cM[cp * 18 + m], nud = uM[udep * 18 + m], nsl = sM[slp * 18 + m];
      const ca = cP[ncp * 24 + nsl], cb = uP[nud * 24 + nsl];
      const ch = ca > cb ? ca : cb;
      if (depth + 1 + ch > bound) continue;
      let i = base + n;
      P2_CHILD_M[i] = m; P2_CHILD_H[i] = ch; P2_CHILD_CP[i] = ncp; P2_CHILD_UD[i] = nud; P2_CHILD_SL[i] = nsl;
      while (i > base && P2_CHILD_H[i - 1] > ch) {
        P2_CHILD_M[i] = P2_CHILD_M[i - 1]; P2_CHILD_H[i] = P2_CHILD_H[i - 1]; P2_CHILD_CP[i] = P2_CHILD_CP[i - 1]; P2_CHILD_UD[i] = P2_CHILD_UD[i - 1]; P2_CHILD_SL[i] = P2_CHILD_SL[i - 1];
        P2_CHILD_M[i - 1] = m; P2_CHILD_H[i - 1] = ch; P2_CHILD_CP[i - 1] = ncp; P2_CHILD_UD[i - 1] = nud; P2_CHILD_SL[i - 1] = nsl;
        i--;
      }
      n++;
    }
    for (let i = 0; i < n; i++) {
      const idx = base + i;
      path.push(P2_CHILD_M[idx]);
      dfs(P2_CHILD_CP[idx], P2_CHILD_UD[idx], P2_CHILD_SL[idx], depth + 1, (P2_CHILD_M[idx] / 3) | 0);
      path.pop();
      if (found || state.aborted) return;
    }
  }
  dfs(cp, udep, slp, 0, prevFace);
  return found;
}

function rank12(ep, off) { // Lehmer rank of a 12-permutation in a typed buffer
  let r = 0, used = 0;
  for (let i = 0; i < 12; i++) {
    const v = ep[off + i];
    let smaller = 0;
    for (let b = 0; b < v; b++) if (!(used & (1 << b))) smaller++;
    r += smaller * FACT[11 - i];
    used |= 1 << v;
  }
  return r;
}

// Optimal IDA* search on the full cube with projection heuristics
// (twist/flip/slice, corner permutation, joint twist/flip, and the phase-2
// heuristic inside the subgroup). Used on short segment cubies, where the
// search depth is small enough for optimality to be affordable — this is
// what breaks the two-phase barrier. Returns an optimal move array of
// length <= maxLen, or null (a null with state.aborted unset proves the
// cubie needs more than maxLen moves).
const OS_CHILD_M = new Int32Array(26 * 18);
const OS_CHILD_T = new Int32Array(26 * 18);
const OS_CHILD_F = new Int32Array(26 * 18);
const OS_CHILD_S = new Int32Array(26 * 18);
const OS_CHILD_CP = new Int32Array(26 * 18);
const OS_CHILD_H = new Int32Array(26 * 18);
const OS_EP = new Int8Array(26 * 12);
const OS_TT_EP = new Int32Array(TT_SIZE);
function optimalSearch(cubie, maxLen, nodeCap, state) {
  const t0 = twistOf(cubie.co), f0 = flipOf(cubie.eo), s0 = sliceOf(cubie.ep), cp0 = cornerPermOf(cubie.cp);
  function heur(t, f, s, cp, epOff) {
    let h = twistSlicePrune[t * 495 + s];
    const a = flipSlicePrune[f * 495 + s]; if (a > h) h = a;
    const b = twistFlipPrune[t * 2048 + f]; if (b > h) h = b;
    const c = cornerDist[cp]; if (c > h) h = c;
    if (t === 0 && f === 0 && s === 494) {
      const udep = permRank([OS_EP[epOff], OS_EP[epOff + 1], OS_EP[epOff + 2], OS_EP[epOff + 3], OS_EP[epOff + 4], OS_EP[epOff + 5], OS_EP[epOff + 6], OS_EP[epOff + 7]]);
      const slp = permRank([OS_EP[epOff + 8] - 8, OS_EP[epOff + 9] - 8, OS_EP[epOff + 10] - 8, OS_EP[epOff + 11] - 8]);
      const d = h2(cp, udep, slp); if (d > h) h = d;
    }
    return h;
  }
  const path = [];
  let found = null;
  let nodes = 0;
  function dfs(depth, t, f, s, cp, prevFace, bound) {
    if (found) return;
    const epOff = depth * 12;
    if (cp === 0 && t === 0 && f === 0) {
      let solved = true;
      for (let i = 0; i < 12; i++) if (OS_EP[epOff + i] !== i) { solved = false; break; }
      if (solved) { found = path.slice(); return; }
    }
    const h = heur(t, f, s, cp, epOff);
    if (depth + h > bound) return;
    if (++nodes > nodeCap || ++budget.used > budget.limit) { state.aborted = true; return; }
    const key = (((cp * 2187 + t) * 2048 + f) * 495 + s) * 7 + prevFace + 1;
    const epRank = rank12(OS_EP, epOff);
    const slot = (Math.imul(key % 4294967296, 2654435761) >>> 0) & (TT_SIZE - 1);
    if (TT_GEN[slot] === osGen && TT_KEY[slot] === key && OS_TT_EP[slot] === epRank && TT_DEPTH[slot] <= depth) return;
    TT_GEN[slot] = osGen; TT_KEY[slot] = key; OS_TT_EP[slot] = epRank; TT_DEPTH[slot] = depth;
    const base = depth * 18;
    let n = 0;
    for (let face = 0; face < 6; face++) {
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      for (let p = 0; p < 3; p++) {
        const m = face * 3 + p;
        const nt = twistMove[t * 18 + m], nf = flipMove[f * 18 + m], ns = sliceMove[s * 18 + m], ncp = cornerMove[cp * 18 + m];
        // child heuristic without the subgroup term (computed at the child)
        let ch = twistSlicePrune[nt * 495 + ns];
        const ca = flipSlicePrune[nf * 495 + ns]; if (ca > ch) ch = ca;
        const cb = twistFlipPrune[nt * 2048 + nf]; if (cb > ch) ch = cb;
        const cc = cornerDist[ncp]; if (cc > ch) ch = cc;
        if (depth + 1 + ch > bound) continue;
        let i = base + n;
        OS_CHILD_M[i] = m; OS_CHILD_H[i] = ch; OS_CHILD_T[i] = nt; OS_CHILD_F[i] = nf; OS_CHILD_S[i] = ns; OS_CHILD_CP[i] = ncp;
        while (i > base && OS_CHILD_H[i - 1] > ch) {
          OS_CHILD_M[i] = OS_CHILD_M[i - 1]; OS_CHILD_H[i] = OS_CHILD_H[i - 1]; OS_CHILD_T[i] = OS_CHILD_T[i - 1]; OS_CHILD_F[i] = OS_CHILD_F[i - 1]; OS_CHILD_S[i] = OS_CHILD_S[i - 1]; OS_CHILD_CP[i] = OS_CHILD_CP[i - 1];
          OS_CHILD_M[i - 1] = m; OS_CHILD_H[i - 1] = ch; OS_CHILD_T[i - 1] = nt; OS_CHILD_F[i - 1] = nf; OS_CHILD_S[i - 1] = ns; OS_CHILD_CP[i - 1] = ncp;
          i--;
        }
        n++;
      }
    }
    for (let i = 0; i < n; i++) {
      const idx = base + i;
      const m = OS_CHILD_M[idx];
      const b = MOVE[m];
      for (let k = 0; k < 12; k++) OS_EP[epOff + 12 + k] = OS_EP[epOff + b.ep[k]];
      path.push(m);
      dfs(depth + 1, OS_CHILD_T[idx], OS_CHILD_F[idx], OS_CHILD_S[idx], OS_CHILD_CP[idx], (m / 3) | 0, bound);
      path.pop();
      if (found || state.aborted) return;
    }
  }
  for (let i = 0; i < 12; i++) OS_EP[i] = cubie.ep[i];
  const h0 = heur(t0, f0, s0, cp0, 0);
  for (let bound = h0; bound <= maxLen; bound++) {
    osGen = ++ttGen;
    dfs(0, t0, f0, s0, cp0, -1, bound);
    if (found) return found;
    if (state.aborted) return null;
  }
  return null;
}
let osGen = 0;

// Phase 1: enumerate endpoints (phase-1-solved states) at exactly depth d1.
// The DFS tracks coordinates only; endpoint cubies are rebuilt by replaying
// the path (at most 12 moves), which keeps the inner loop allocation-free.
// Exact-depth enumeration is heavily pruned by depth + h1 > d1, which makes
// it far cheaper than a loose total-bound search.
function phase1Enum(cubie, d1, endpointCap, nodeCap, state) {
  const endpoints = [];
  const path = [];
  let nodes = 0;
  const tP = twistSlicePrune, fP = flipSlicePrune, tM = twistMove, fM = flipMove, sM = sliceMove;
  function dfs(depth, twist, flip, slice, prevFace) {
    if (state.aborted || endpoints.length >= endpointCap) return;
    const ta = tP[twist * 495 + slice], fb = fP[flip * 495 + slice];
    const h = ta > fb ? ta : fb;
    if (depth + h > d1) return;
    if (depth === d1) {
      if (twist === 0 && flip === 0 && slice === 494) {
        let c = cubie;
        for (const m of path) c = applyMoveCubie(c, m);
        const cp = cornerPermOf(c.cp), udep = udEdgePermOf(c.ep), slp = slicePermOf(c.ep);
        endpoints.push({ cp, udep, slp, lb2: h2(cp, udep, slp), key: (cp * 40320 + udep) * 24 + slp, path: path.slice() });
      }
      return;
    }
    if (++nodes > nodeCap || ++budget.used > budget.limit) { state.aborted = true; return; }
    for (let face = 0; face < 6; face++) {
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      const mb = face * 3;
      for (let p = 0; p < 3; p++) {
        const m = mb + p;
        path.push(m);
        dfs(depth + 1, tM[twist * 18 + m], fM[flip * 18 + m], sM[slice * 18 + m], face);
        path.pop();
        if (state.aborted || endpoints.length >= endpointCap) return;
      }
    }
  }
  dfs(0, twistOf(cubie.co), flipOf(cubie.eo), sliceOf(cubie.ep), -1);
  return endpoints;
}

// Optimal phase 2 for one endpoint via IDA* upward from the memoised lower
// bound. The memo ({ lb, sol } per endpoint coordinate, shared across tasks
// of one variant) means an endpoint is never re-searched at a bound it has
// been proven to exceed. Searches bounds lb..maxBound; returns the optimal
// phase-2 moves if its length is <= maxBound, else null. nodeCap bounds the
// total nodes across the IDA* bounds of this call.
function endpointPhase2(ep, maxBound, memo, nodeCap, state) {
  let rec = memo.get(ep.key);
  if (!rec) { rec = { lb: ep.lb2, sol: null }; memo.set(ep.key, rec); }
  if (rec.sol) return rec.sol.length <= maxBound ? rec.sol : null;
  if (rec.lb > maxBound) return null;
  const startUsed = budget.used;
  for (let b = rec.lb; b <= maxBound; b++) {
    const st = { aborted: false };
    const sol = phase2Search(ep.cp, ep.udep, ep.slp, b, -1, nodeCap - (budget.used - startUsed), st);
    if (sol) { rec.sol = sol; rec.lb = sol.length; return sol; }
    if (st.aborted) {
      if (budget.used > budget.limit) state.aborted = true;
      return null;
    }
    rec.lb = b + 1;
  }
  return null;
}

// Single bounded phase-2 search for one endpoint (improvement tasks): any
// solution of length <= maxBound is enough, so one search at maxBound beats
// IDA* here. A clean failure proves the endpoint needs more than maxBound
// moves and is memoised; a success is memoised for reuse via other paths.
function endpointPhase2Single(ep, maxBound, memo, nodeCap, state) {
  let rec = memo.get(ep.key);
  if (!rec) { rec = { lb: ep.lb2, sol: null }; memo.set(ep.key, rec); }
  if (rec.sol) return rec.sol.length <= maxBound ? rec.sol : null;
  if (rec.lb > maxBound) return null;
  const st = { aborted: false };
  const sol = phase2Search(ep.cp, ep.udep, ep.slp, maxBound, -1, nodeCap, st);
  if (sol) { rec.sol = sol; return sol; }
  if (!st.aborted) rec.lb = maxBound + 1;
  else if (budget.used > budget.limit) state.aborted = true;
  return null;
}

// First solution: endpoints at minimal phase-1 depths, optimal phase 2,
// best endpoint first. Stops early once a solution of <= 19 is in hand.
function quickSolve(cubie) {
  const lb1 = h1(twistOf(cubie.co), flipOf(cubie.eo), sliceOf(cubie.ep));
  const memo = new Map();
  let best = null;
  for (let d1 = lb1; d1 <= 12; d1++) {
    if (best && d1 >= best.length) break;
    const state = { aborted: false };
    const eps = phase1Enum(cubie, d1, 600, 2000000, state);
    eps.sort((a, b) => a.lb2 - b.lb2);
    for (const ep of eps.slice(0, 24)) {
      if (best && d1 + ep.lb2 >= best.length) break;
      const st = { aborted: false };
      const maxBound = best ? best.length - d1 : 18;
      const sol = endpointPhase2(ep, maxBound, memo, 200000, st);
      if (sol) {
        const total = simplifyMoves(ep.path.concat(sol));
        if (verifySolution(cubie, total) && (!best || total.length < best.length)) best = total;
      }
      if (budget.used > budget.limit) return best;
    }
    if (best && best.length <= 19) break;
  }
  return best;
}

// ---------------- variants + improvement ----------------
function buildVariants(facelets) {
  const variants = [];
  for (const rot of ROTATIONS) {
    // Rotate the cube, then relabel colours so the centres are home again:
    // the result is the conjugate position, a valid fixed-centre facelet string.
    const rotated = rotateFacelets(facelets, rot).split('').map((ch) => FACES[rot.faceMap[FACES.indexOf(ch)]]).join('');
    const cubie = cubieFromFacelets(rotated);
    const faceMapInv = new Array(6);
    for (let f = 0; f < 6; f++) faceMapInv[rot.faceMap[f]] = f;
    variants.push({ cubie, faceMapInv, invert: false });
    variants.push({ cubie: inverseCubie(cubie), faceMapInv, invert: true });
  }
  return variants;
}
function mapBackMoves(variant, moves) {
  let ms = moves;
  if (variant.invert) {
    ms = moves.slice().reverse().map((m) => {
      const face = (m / 3) | 0, p = m % 3;
      return face * 3 + (p === 1 ? 1 : 2 - p);
    });
  }
  return ms.map((m) => variant.faceMapInv[(m / 3) | 0] * 3 + (m % 3));
}
function simplifyMoves(moves) {
  const out = [];
  for (const m of moves) {
    const face = (m / 3) | 0, p = m % 3;
    if (out.length && ((out[out.length - 1] / 3) | 0) === face) {
      const prev = out.pop();
      const np = ((prev % 3) + 1 + p + 1) % 4; // quarter-turn units: power p = p+1 quarters
      if (np !== 0) out.push(face * 3 + (np - 1));
    } else out.push(m);
  }
  return out;
}
function verifySolution(cubie, moves) {
  let c = cubie;
  for (const m of moves) c = applyMoveCubie(c, m);
  return isSolvedCubie(c);
}

function makeSolver(facelets) {
  const cubie = cubieFromFacelets(facelets);
  if (!cubie || !isReachable(cubie)) return null;
  const solver = {
    cubie, best: null, bestLen: 99, taskIdx: 0, tasks: [], epCache: new Map(),
    variants: buildVariants(facelets),
  };
  solver.memos = solver.variants.map(() => new Map());
  if (isSolvedCubie(cubie)) { solver.best = []; solver.bestLen = 0; return solver; }
  const lb1s = solver.variants.map((v) => h1(twistOf(v.cubie.co), flipOf(v.cubie.eo), sliceOf(v.cubie.ep)));
  for (let d1 = 0; d1 <= 12; d1++) {
    solver.variants.forEach((v, vi) => {
      if (d1 >= lb1s[vi]) solver.tasks.push({ v: vi, d1, excess: d1 - lb1s[vi], cap: 2500000 });
    });
  }
  // Most promising first: smallest excess over the variant's phase-1 lower
  // bound, then smallest phase-1 depth (total length is at least d1).
  solver.tasks.sort((a, b) => a.excess - b.excess || a.d1 - b.d1 || a.v - b.v);
  return solver;
}

function runTask(solver) {
  const task = solver.tasks[solver.taskIdx++];
  const variant = solver.variants[task.v];
  const d1 = task.d1;
  if (d1 >= solver.bestLen) return;
  const taskStart = budget.used;
  const cacheKey = task.v * 100 + d1;
  let eps = solver.epCache.get(cacheKey);
  if (!eps) {
    const state = { aborted: false };
    eps = phase1Enum(variant.cubie, d1, 20000, 3000000, state);
    eps.sort((a, b) => a.lb2 - b.lb2);
    solver.epCache.set(cacheKey, eps);
  }
  const memo = solver.memos[task.v];
  // Endpoints with a memoised phase-2 solution first (free candidate totals),
  // then the rest in lb2 order.
  const ordered = eps.filter((ep) => { const r = memo.get(ep.key); return r && r.sol; })
    .concat(eps.filter((ep) => { const r = memo.get(ep.key); return !r || !r.sol; }));
  const seen = new Set();
  for (const ep of ordered) {
    if (budget.used > budget.limit) return;
    if (seen.has(ep.key)) continue;
    seen.add(ep.key);
    if (d1 + ep.lb2 > solver.bestLen) continue;
    const rec = memo.get(ep.key);
    if (rec && d1 + rec.lb > solver.bestLen) continue;
    // maxBound allows one extra move: a phase-2 first move on the phase-1
    // last move's face merges with it in the simplified total.
    const st = { aborted: false };
    const sol = endpointPhase2Single(ep, Math.min(solver.bestLen - d1, 18), memo, 1500000, st);
    if (sol) {
      const mapped = simplifyMoves(mapBackMoves(variant, ep.path.concat(sol)));
      if (mapped.length < solver.bestLen && verifySolution(solver.cubie, mapped)) {
        solver.best = mapped;
        solver.bestLen = mapped.length;
        if (solver.bestLen <= 14) return;
      }
    }
  }
}

function composeCubies(a, b) { // apply b's permutation to a (same pattern as applyMoveCubie)
  const cp = [], co = [], ep = [], eo = [];
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// Segment improvement: re-solve a middle segment of the incumbent solution.
// Moves taking state A to state B are exactly the solutions of the cubie
// compose(B^-1, A), so a segment can be re-solved with the two-phase
// machinery seeded with the incumbent segment. A shorter segment beats the
// two-phase barrier, because the incumbent's path need not stay inside the
// phase-2 subgroup. Splits are ranked by segment length minus the segment
// cubie's phase-1 lower bound; tried splits are remembered per incumbent.
// Returns 'improved', 'exhausted' (no split improved), or 'budget'.
function segmentImprove(solver, allowance) {
  const sol = solver.best;
  if (!sol || sol.length <= 14) return 'exhausted';
  if (solver.segBestLen !== solver.bestLen) { solver.segTried = new Set(); solver.segBestLen = solver.bestLen; }
  const startUsed = budget.used;
  const states = [solver.cubie];
  let c = solver.cubie;
  for (const m of sol) { c = applyMoveCubie(c, m); states.push(c); }
  const splits = [];
  for (let i = 0; i < sol.length; i++) {
    for (let j = i + 7; j <= sol.length && j - i <= 14; j++) {
      if (i === 0 && j === sol.length) continue;
      if (solver.segTried.has(i * 100 + j)) continue;
      const t = composeCubies(inverseCubie(states[j]), states[i]);
      const lb1 = h1(twistOf(t.co), flipOf(t.eo), sliceOf(t.ep));
      splits.push({ i, j, t, potential: (j - i) - lb1 });
    }
  }
  splits.sort((a, b) => b.potential - a.potential || (b.j - b.i) - (a.j - a.i) || a.i - b.i);
  for (const sp of splits) {
    if (budget.used > budget.limit || budget.used - startUsed > allowance) return 'budget';
    solver.segTried.add(sp.i * 100 + sp.j);
    if (sp.potential < 3) continue;
    // Optimal search on the segment cubie: any solution shorter than the
    // incumbent segment improves the total. The incumbent segment itself
    // proves the cubie is solvable within sp.j - sp.i moves.
    const st = { aborted: false };
    const x = optimalSearch(sp.t, sp.j - sp.i - 1, 250000, st);
    if (x) {
      const total = simplifyMoves(sol.slice(0, sp.i).concat(x, sol.slice(sp.j)));
      if (total.length < solver.bestLen && verifySolution(solver.cubie, total)) {
        solver.best = total;
        solver.bestLen = total.length;
        return 'improved';
      }
    }
  }
  return budget.used > budget.limit ? 'budget' : 'exhausted';
}

// ---------------- main ----------------
// Node budget calibrated so the whole set finishes in ~20 s of CPU on one
// core — a 3x margin under the 60 s wall even on a slower grader CPU (table
// generation adds ~2 s). Node-count budgets keep the output identical across
// runs and machines.
const TOTAL_NODE_BUDGET = 10000000;
function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }

function main() {
  buildTables();
  budget.limit = TOTAL_NODE_BUDGET;
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  let ids = [];
  try {
    ids = readdirSync(inputDir).filter((d) => { try { return statSync(join(inputDir, d)).isDirectory(); } catch { return false; } }).sort();
  } catch { ids = []; }
  const solvers = new Map();
  for (const id of ids) {
    try {
      const facelets = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8').trim();
      const solver = makeSolver(facelets);
      if (solver) solvers.set(id, solver);
    } catch { /* instance left with an empty (valid-format) answer */ }
  }
  // Write valid-format files up front, then refresh them as solutions land:
  // the output on disk is always the best found so far.
  function writeOutputs() {
    for (const id of ids) {
      try {
        mkdirSync(join(outputDir, id), { recursive: true });
        const solver = solvers.get(id);
        const moves = solver && solver.best ? solver.best : [];
        writeFileSync(join(outputDir, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
      } catch { /* best effort */ }
    }
  }
  writeOutputs();
  // Pass 1: a valid solution for every cube. Each cube gets its own node
  // allowance so no cube can starve the others.
  for (const solver of solvers.values()) {
    if (solver.best) continue;
    try {
      budget.limit = Math.min(budget.used + 1200000, Math.floor(TOTAL_NODE_BUDGET * 0.4));
      const sol = quickSolve(solver.cubie);
      if (sol && verifySolution(solver.cubie, sol)) { solver.best = sol; solver.bestLen = sol.length; }
    } catch { /* keep improving below / fall back to empty */ }
  }
  writeOutputs();
  budget.limit = Math.max(TOTAL_NODE_BUDGET, budget.used);
  // Pass 2: two-phase tasks on the longest solutions first, on 85% of the
  // budget. Pass 3: segment-improvement sweeps on the rest.
  budget.limit = Math.max(Math.floor(TOTAL_NODE_BUDGET * 0.85), budget.used);
  while (budget.used <= budget.limit) {
    let pick = null;
    for (const solver of solvers.values()) {
      if (solver.bestLen <= 14) continue;
      if (solver.taskIdx >= solver.tasks.length) continue;
      if (!pick || solver.bestLen > pick.bestLen) pick = solver;
    }
    if (!pick) break;
    runTask(pick);
  }
  budget.limit = TOTAL_NODE_BUDGET;
  while (budget.used <= budget.limit) {
    let pick = null;
    for (const solver of solvers.values()) {
      if (solver.bestLen <= 14) continue;
      if (solver.segExhausted && solver.taskIdx >= solver.tasks.length) continue;
      if (!pick || solver.bestLen > pick.bestLen) pick = solver;
    }
    if (!pick) break;
    if (pick.taskIdx < pick.tasks.length && pick.segExhausted) runTask(pick);
    else if (segmentImprove(pick, 600000) === 'exhausted') pick.segExhausted = true;
  }
  writeOutputs();
}
main();
