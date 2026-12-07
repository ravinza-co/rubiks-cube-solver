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
// Phase-2 lower bound from the corner permutation alone: the minimum over
// slice permutations of the (corner, slice) projection distance. Valid for
// any endpoint with that corner permutation. CP_LB_DROP is the largest
// amount this bound can fall under one arbitrary move, which makes it a
// sound pruning bound mid-phase-1: an endpoint d moves below a node has
// phase 2 >= cpLB2[cp] - CP_LB_DROP * d.
const cpLB2 = new Uint8Array(40320);
let CP_LB_DROP = 1;
function buildTables() {
  buildMoveTables();
  buildPruning(twistSlicePrune, 2187, 495, 0, 494, twistMove, sliceMove, ALL_MOVES);
  buildPruning(flipSlicePrune, 2048, 495, 0, 494, flipMove, sliceMove, ALL_MOVES);
  buildPruning(cornerSlicePrune, 40320, 24, 0, 0, cornerMove, slicePermMove, PHASE2_MOVES);
  buildPruning(udEdgeSlicePrune, 40320, 24, 0, 0, udEdgeMove, slicePermMove, PHASE2_MOVES);
  buildPruning(cornerDist, 40320, 1, 0, 0, cornerMove, ZERO_MOVE, ALL_MOVES);
  buildPruning(twistFlipPrune, 2187, 2048, 0, 0, twistMove, flipMove, ALL_MOVES);
  for (let cp = 0; cp < 40320; cp++) {
    let best = 255;
    for (let slp = 0; slp < 24; slp++) { const v = cornerSlicePrune[cp * 24 + slp]; if (v < best) best = v; }
    cpLB2[cp] = best === 255 ? 0 : best;
  }
  for (let cp = 0; cp < 40320; cp++) for (let m = 0; m < 18; m++) {
    const drop = cpLB2[cp] - cpLB2[cornerMove[cp * 18 + m]];
    if (drop > CP_LB_DROP) CP_LB_DROP = drop;
  }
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
// Stage node counters for MAKEFUN_DEBUG diagnostics (zero effect otherwise).
const stageNodes = { enum: 0, dive: 0, p2opt: 0, seg: 0, ida: 0, other: 0 };
// Accepted-improvement counters per method (MAKEFUN_DEBUG diagnostics).
const winCounts = { segBall: 0, segTp: 0, segIda: 0, shuffle: 0, idaBound: 0, idaUp: 0 };
function stageMark(name, from) { stageNodes[name] += budget.used - from; }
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
  const c = twistFlipPrune[twist * 2048 + flip];
  return Math.max(a === 255 ? 0 : a, b === 255 ? 0 : b, c === 255 ? 0 : c);
}
function h2(cp, udep, slp) {
  const a = cornerSlicePrune[cp * 24 + slp];
  const b = udEdgeSlicePrune[udep * 24 + slp];
  return Math.max(a === 255 ? 0 : a, b === 255 ? 0 : b);
}
// Admissible full-cube lower bound: the strongest projection heuristic
// available at the root (same terms the optimal search uses per node).
function fullLB(cubie) {
  const t = twistOf(cubie.co), f = flipOf(cubie.eo), s = sliceOf(cubie.ep), cp = cornerPermOf(cubie.cp);
  let h = twistSlicePrune[t * 495 + s];
  const a = flipSlicePrune[f * 495 + s]; if (a > h) h = a;
  const b = twistFlipPrune[t * 2048 + f]; if (b > h) h = b;
  const c = cornerDist[cp]; if (c > h) h = c;
  if (t === 0 && f === 0 && s === 494) {
    const d = h2(cp, udEdgePermOf(cubie.ep), slicePermOf(cubie.ep)); if (d > h) h = d;
  }
  const pd = edgePDBHeurCubie(cubie);
  if (pd > h) h = pd;
  return h;
}

// ---------------- edge pattern databases ----------------
// Two 5-edge pattern databases: exact distances for the positions,
// permutation and orientations of five tracked edges, ignoring the
// rest of the cube. Each is an admissible full-cube heuristic; the max
// of the two lifts IDA* lower bounds by several moves, which is what
// makes bounded full-cube and segment searches close their gaps.
// Coordinate: (combination of the 5 occupied positions, permutation of
// the tracked edges over those positions, orientation bits in position
// order) = 792 * 120 * 32 states.
const PDB_SETS = [[0, 1, 2, 3, 8], [4, 5, 6, 7, 10]];
const PDB_N = 792 * 120 * 32;
const edgePDBs = [];
const COMBO_RANK = new Int32Array(4096).fill(-1);
const COMBO_POS = [];
{
  let c = 0;
  for (let mask = 0; mask < 4096; mask++) {
    let pc = 0;
    for (let b = 0; b < 12; b++) if (mask & (1 << b)) pc++;
    if (pc !== 5) continue;
    COMBO_RANK[mask] = c++;
    const pos = [];
    for (let b = 0; b < 12; b++) if (mask & (1 << b)) pos.push(b);
    COMBO_POS.push(pos);
  }
}
const PERM_RANK_OF = new Int16Array(1 << 15).fill(-1);
const PERM_ORDER = [];
{
  const used = [false, false, false, false, false];
  const cur = [];
  (function gen() {
    if (cur.length === 5) {
      let packed = 0;
      for (let k = 0; k < 5; k++) packed |= cur[k] << (3 * k);
      PERM_RANK_OF[packed] = PERM_ORDER.length;
      PERM_ORDER.push(cur.slice());
      return;
    }
    for (let v = 0; v < 5; v++) if (!used[v]) { used[v] = true; cur.push(v); gen(); cur.pop(); used[v] = false; }
  })();
}
const INV_EP = MOVE.map((mv) => {
  const inv = new Array(12);
  for (let to = 0; to < 12; to++) inv[mv.ep[to]] = to;
  return inv;
});
const pdbOrder = new Int32Array(5);
function pdbEncode(pos, ori) {
  let mask = 0;
  for (let i = 0; i < 5; i++) { mask |= 1 << pos[i]; pdbOrder[i] = i; }
  for (let i = 1; i < 5; i++) {
    const v = pdbOrder[i];
    let j = i - 1;
    while (j >= 0 && pos[pdbOrder[j]] > pos[v]) { pdbOrder[j + 1] = pdbOrder[j]; j--; }
    pdbOrder[j + 1] = v;
  }
  let packed = 0, bits = 0;
  for (let k = 0; k < 5; k++) { packed |= pdbOrder[k] << (3 * k); if (ori[pdbOrder[k]]) bits |= 1 << k; }
  return (COMBO_RANK[mask] * 120 + PERM_RANK_OF[packed]) * 32 + bits;
}
// Transition tables shared by both databases: for every (combination,
// permutation, move), the resulting combination/permutation and the
// orientation-bit transform (source slot and xor bit per slot). With
// these, breadth-first expansion is a handful of table lookups.
const PDB_TRANS_BASE = new Int32Array(792 * 120 * 18);
const PDB_TRANS_ORI = new Int32Array(792 * 120 * 18);
{
  const pos = new Int32Array(5), npos = new Int32Array(5), slotOf = new Int32Array(5);
  for (let combo = 0; combo < 792; combo++) {
    const positions = COMBO_POS[combo];
    for (let perm = 0; perm < 120; perm++) {
      const order = PERM_ORDER[perm];
      for (let k = 0; k < 5; k++) { pos[order[k]] = positions[k]; slotOf[order[k]] = k; }
      for (let m = 0; m < 18; m++) {
        const inv = INV_EP[m], eod = MOVE[m].eo;
        let mask = 0;
        for (let i = 0; i < 5; i++) { npos[i] = inv[pos[i]]; mask |= 1 << npos[i]; pdbOrder[i] = i; }
        for (let i = 1; i < 5; i++) {
          const v = pdbOrder[i];
          let j = i - 1;
          while (j >= 0 && npos[pdbOrder[j]] > npos[v]) { pdbOrder[j + 1] = pdbOrder[j]; j--; }
          pdbOrder[j + 1] = v;
        }
        let packed = 0, src = 0, xr = 0;
        for (let k = 0; k < 5; k++) {
          const e = pdbOrder[k];
          packed |= e << (3 * k);
          src |= slotOf[e] << (3 * k);
          if (eod[npos[e]]) xr |= 1 << k;
        }
        const t = (combo * 120 + perm) * 18 + m;
        PDB_TRANS_BASE[t] = COMBO_RANK[mask] * 120 + PERM_RANK_OF[packed];
        PDB_TRANS_ORI[t] = (src << 5) | xr;
      }
    }
  }
}
function buildEdgePDB(set) {
  const pdb = new Uint8Array(PDB_N).fill(255);
  const pos = new Int32Array(5), ori = new Int32Array(5);
  for (let i = 0; i < 5; i++) { pos[i] = set[i]; ori[i] = 0; }
  const start = pdbEncode(pos, ori);
  pdb[start] = 0;
  let frontier = [start];
  for (let d = 1; frontier.length; d++) {
    const next = [];
    for (const idx of frontier) {
      const cpBase = ((idx / 32) | 0) * 18;
      const bits = idx % 32;
      for (let m = 0; m < 18; m++) {
        const t = cpBase + m;
        const o = PDB_TRANS_ORI[t];
        let nbits = 0;
        for (let k = 0; k < 5; k++) nbits |= ((((bits >> ((o >> (3 * k + 5)) & 7)) & 1) ^ ((o >> k) & 1)) << k);
        const nidx = PDB_TRANS_BASE[t] * 32 + nbits;
        if (pdb[nidx] === 255) { pdb[nidx] = d; next.push(nidx); }
      }
    }
    frontier = next;
  }
  return pdb;
}
function buildPDBs() {
  for (const set of PDB_SETS) edgePDBs.push(buildEdgePDB(set));
}
const pdbPos = new Int32Array(5), pdbOri = new Int32Array(5), pdbInv = new Int32Array(12);
function edgePDBHeurEP(epOff) {
  if (!edgePDBs.length) return 0;
  for (let k = 0; k < 12; k++) pdbInv[IDA_EP[epOff + k]] = k;
  let h = 0;
  for (let s = 0; s < 2; s++) {
    const set = PDB_SETS[s];
    for (let i = 0; i < 5; i++) { const p = pdbInv[set[i]]; pdbPos[i] = p; pdbOri[i] = IDA_EO[epOff + p]; }
    const v = edgePDBs[s][pdbEncode(pdbPos, pdbOri)];
    if (v > h) h = v;
  }
  return h;
}
function edgePDBHeurCubie(cubie) {
  if (!edgePDBs.length) return 0;
  for (let k = 0; k < 12; k++) pdbInv[cubie.ep[k]] = k;
  let h = 0;
  for (let s = 0; s < 2; s++) {
    const set = PDB_SETS[s];
    for (let i = 0; i < 5; i++) { const p = pdbInv[set[i]]; pdbPos[i] = p; pdbOri[i] = cubie.eo[p]; }
    const v = edgePDBs[s][pdbEncode(pdbPos, pdbOri)];
    if (v > h) h = v;
  }
  return h;
}

// ---------------- backward balls (exact short distances) ----------------
// Phase-2 ball to depth 8: every subgroup state within 8 moves of solved,
// with its exact distance and a solving move. Forward phase-2 search only
// needs to reach the ball, which makes optimal phase 2 cheap and gives
// exact lower bounds for most good endpoints.
function invMove(m) { const p = m % 3; return m - p + (p === 1 ? 1 : 2 - p); }
const P2B_CAP = 1 << 23;
const p2bKey = new Float64Array(P2B_CAP).fill(-1);
const p2bDist = new Uint8Array(P2B_CAP);
const p2bMove = new Int8Array(P2B_CAP);
function p2bSlot(key) {
  const cp = (key / 967680) | 0;
  const rem = key - cp * 967680;
  const h = (Math.imul(cp * 40320 + ((rem / 24) | 0), 2654435761) ^ Math.imul((rem % 24) + 1, 40503)) >>> 0;
  let slot = h & (P2B_CAP - 1);
  while (p2bKey[slot] !== -1 && p2bKey[slot] !== key) slot = (slot + 1) & (P2B_CAP - 1);
  return slot;
}
function p2bSlot3(cp, ud, sl) {
  const key = (cp * 40320 + ud) * 24 + sl;
  let slot = (Math.imul(cp * 40320 + ud, 2654435761) ^ Math.imul(sl + 1, 40503)) & (P2B_CAP - 1);
  while (p2bKey[slot] !== -1 && p2bKey[slot] !== key) slot = (slot + 1) & (P2B_CAP - 1);
  return slot;
}
function buildP2Ball() {
  let frontier = new Float64Array([0]);
  const s0 = p2bSlot(0); p2bKey[s0] = 0; p2bDist[s0] = 0; p2bMove[s0] = -1;
  for (let depth = 1; depth <= 8; depth++) {
    const next = [];
    for (let fi = 0; fi < frontier.length; fi++) {
      const key = frontier[fi];
      const sl = key % 24;
      const ud = ((key / 24) | 0) % 40320;
      const cp = (key / 967680) | 0;
      for (let mi = 0; mi < 10; mi++) {
        const m = PHASE2_MOVES[mi];
        const ncp = cornerMove[cp * 18 + m], nud = udEdgeMove[ud * 18 + m], nsl = slicePermMove[sl * 18 + m];
        const nkey = (ncp * 40320 + nud) * 24 + nsl;
        const slot = p2bSlot3(ncp, nud, nsl);
        if (p2bKey[slot] === -1) { p2bKey[slot] = nkey; p2bDist[slot] = depth; p2bMove[slot] = invMove(m); next.push(nkey); }
      }
    }
    frontier = Float64Array.from(next);
  }
}
function p2BallDist(cp, ud, sl) { const key = (cp * 40320 + ud) * 24 + sl; const slot = p2bSlot3(cp, ud, sl); return p2bKey[slot] === key ? p2bDist[slot] : 99; }
function p2BallPath(cp, ud, sl) {
  const path = [];
  while (!(cp === 0 && ud === 0 && sl === 0)) {
    const key = (cp * 40320 + ud) * 24 + sl;
    const slot = p2bSlot3(cp, ud, sl);
    if (p2bKey[slot] !== key) return null;
    const m = p2bMove[slot];
    path.push(m);
    cp = cornerMove[cp * 18 + m]; ud = udEdgeMove[ud * 18 + m]; sl = slicePermMove[sl * 18 + m];
  }
  return path;
}
// Exact phase-2 distance up to cap (cap 9 or 10) by lookahead into the
// depth-8 ball: a state outside the ball has distance 9 exactly when a
// child sits at ball distance 8, and distance 10 exactly when a child
// has distance 9. Returns { d, path } with the exact distance and a
// solving path when d <= cap, or null when the distance is proven
// greater than cap (every child proven beyond cap - 1). This gives
// ball-9/10 pruning and completion at the search boundary without
// storing the much larger depth-9/10 balls.
function p2Exact(cp, ud, sl, cap) {
  const bd = p2BallDist(cp, ud, sl);
  if (bd < 99) return { d: bd, path: p2BallPath(cp, ud, sl) };
  if (cap <= 8) return null;
  let bestD = 99, bestPath = null;
  for (let mi = 0; mi < 10; mi++) {
    const m = PHASE2_MOVES[mi];
    const ncp = cornerMove[cp * 18 + m], nud = udEdgeMove[ud * 18 + m], nsl = slicePermMove[sl * 18 + m];
    const sub = p2Exact(ncp, nud, nsl, cap - 1);
    if (sub && sub.d + 1 < bestD) {
      bestD = sub.d + 1;
      bestPath = [m].concat(sub.path);
      if (bestD === 9) break; // cannot beat 9 outside the ball
    }
  }
  return bestD <= cap ? { d: bestD, path: bestPath } : null;
}
// Full-cube ball to depth 5: exact distances for shallow cubies (segment
// wins and IDA* tails). Key: ep packed base-12 plus (cp, twist, flip).
const POW12 = []; { let p = 1; for (let i = 0; i < 12; i++) { POW12.push(p); p *= 12; } }
function epPack(ep) { let k = 0; for (let i = 0; i < 12; i++) k += ep[i] * POW12[i]; return k; }
const FB_CAP = 1 << 21;
const fbK1 = new Float64Array(FB_CAP).fill(-1);
const fbK2 = new Float64Array(FB_CAP);
const fbDist = new Uint8Array(FB_CAP);
const fbMove = new Int8Array(FB_CAP);
function fbSlot(k1, k2) {
  let h = (Math.imul(k1 % 4294967296, 2654435761) ^ Math.imul(Math.floor(k1 / 4294967296), 40503) ^ Math.imul(k2 % 4294967296, 1597334677)) >>> 0;
  let slot = h & (FB_CAP - 1);
  while (fbK1[slot] !== -1 && (fbK1[slot] !== k1 || fbK2[slot] !== k2)) slot = (slot + 1) & (FB_CAP - 1);
  return slot;
}
function buildFBall() {
  const idEp = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];
  let frontier = [[0, 0, 0, idEp]];
  const s0 = fbSlot(epPack(idEp), 0); fbK1[s0] = epPack(idEp); fbK2[s0] = 0; fbDist[s0] = 0; fbMove[s0] = -1;
  for (let depth = 1; depth <= 5; depth++) {
    const next = [];
    for (const [cp, tw, fl, ep] of frontier) {
      for (let m = 0; m < 18; m++) {
        const ncp = cornerMove[cp * 18 + m], ntw = twistMove[tw * 18 + m], nfl = flipMove[fl * 18 + m];
        const b = MOVE[m];
        const nep = new Array(12);
        for (let k = 0; k < 12; k++) nep[k] = ep[b.ep[k]];
        const k1 = epPack(nep), k2 = (ncp * 2187 + ntw) * 2048 + nfl;
        const slot = fbSlot(k1, k2);
        if (fbK1[slot] === -1) { fbK1[slot] = k1; fbK2[slot] = k2; fbDist[slot] = depth; fbMove[slot] = invMove(m); next.push([ncp, ntw, nfl, nep]); }
      }
    }
    frontier = next;
  }
}
function fbDistOf(cp, tw, fl, epArr) {
  const k1 = epPack(epArr), k2 = (cp * 2187 + tw) * 2048 + fl;
  const slot = fbSlot(k1, k2);
  return fbK1[slot] === k1 && fbK2[slot] === k2 ? fbDist[slot] : 99;
}
function fbPathOf(cp, tw, fl, epArr) {
  const path = [];
  let ep = epArr.slice();
  while (!(cp === 0 && tw === 0 && fl === 0 && ep.every((v, i) => v === i))) {
    const k1 = epPack(ep), k2 = (cp * 2187 + tw) * 2048 + fl;
    const slot = fbSlot(k1, k2);
    if (fbK1[slot] !== k1 || fbK2[slot] !== k2) return null;
    const m = fbMove[slot];
    path.push(m);
    cp = cornerMove[cp * 18 + m]; tw = twistMove[tw * 18 + m]; fl = flipMove[fl * 18 + m];
    const b = MOVE[m];
    ep = ep.map((_, k) => ep[b.ep[k]]);
  }
  return path;
}
function fullLB2(cubie) {
  const bd = fbDistOf(cornerPermOf(cubie.cp), twistOf(cubie.co), flipOf(cubie.eo), cubie.ep);
  return bd < 99 ? bd : fullLB(cubie);
}

// Fast phase 2: DFS with transposition table and exact ball pruning.
// Finds any solution of length <= bound; exhaustion proves none exists.
// Node counting goes through the shared budget counter.
const P2_TTN = 1 << 22;
const p2TTK = new Float64Array(P2_TTN);
const p2TTD = new Int16Array(P2_TTN);
const p2TTG = new Int32Array(P2_TTN);
let p2Gen = 0;
// Persistent fail table: state -> largest remaining bound at which the
// state was exhaustively proven unsolvable. Entries are recorded only
// from subtrees with no generation-table prunes, so every entry is a
// standalone proof that later dives can trust at equal or smaller
// remaining bounds. Decreasing-bound re-solves revisit the same states
// constantly; this table turns those revisits into O(1) prunes.
const p2TTFK = new Float64Array(P2_TTN).fill(-1);
const p2TTF = new Int16Array(P2_TTN);
let p2GenPrunes = 0;
const C_M = new Int32Array(24 * 10), C_CP = new Int32Array(24 * 10), C_UD = new Int32Array(24 * 10), C_SL = new Int32Array(24 * 10), C_H = new Int32Array(24 * 10), C_BD = new Int32Array(24 * 10);
function phase2Fast(cp, ud, sl, bound, nodeLimit) {
  const path = [];
  let found = null;
  const gen = ++p2Gen;
  const cP = cornerSlicePrune, uP = udEdgeSlicePrune, cM = cornerMove, uM = udEdgeMove, sM = slicePermMove;
  function dfs(cp, ud, sl, depth, prevFace, bd) {
    if (found) return;
    if (cp === 0 && ud === 0 && sl === 0) { found = path.slice(); return; }
    if (++budget.used > nodeLimit) return;
    if (bd <= bound - depth) { found = path.concat(p2BallPath(cp, ud, sl)); return; }
    if (bd < 99) return; // exact distance known and too large for this bound
    // Boundary lookahead: at remaining bound 9-10 the exact distance is
    // decidable by probing one or two levels into the ball, so the node
    // either completes immediately or is pruned with proof.
    if (bound - depth === 9 || bound - depth === 10) {
      const ex = p2Exact(cp, ud, sl, bound - depth);
      if (ex) found = path.concat(ex.path);
      return;
    }
    const a = cP[cp * 24 + sl], b = uP[ud * 24 + sl];
    const h = a > b ? a : b;
    if (depth + h > bound) return;
    const key = ((cp * 40320 + ud) * 24 + sl) * 7 + prevFace + 1;
    const slot = (Math.imul(cp * 40320 + ud, 2654435761) ^ Math.imul(sl * 7 + prevFace + 1, 40503)) & (P2_TTN - 1);
    if (p2TTFK[slot] === key && p2TTF[slot] >= bound - depth) return;
    if (p2TTG[slot] === gen && p2TTK[slot] === key && p2TTD[slot] <= depth) { p2GenPrunes++; return; }
    p2TTG[slot] = gen; p2TTK[slot] = key; p2TTD[slot] = depth;
    const pruneMark = p2GenPrunes;
    const base = depth * 10;
    let n = 0;
    for (let mi = 0; mi < 10; mi++) {
      const m = PHASE2_MOVES[mi];
      const face = (m / 3) | 0;
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      const ncp = cM[cp * 18 + m], nud = uM[ud * 18 + m], nsl = sM[sl * 18 + m];
      const nbd = p2BallDist(ncp, nud, nsl);
      let ch;
      if (nbd < 99) ch = nbd;
      else { const ca = cP[ncp * 24 + nsl], cb = uP[nud * 24 + nsl]; ch = ca > cb ? ca : cb; }
      if (depth + 1 + ch > bound) continue;
      let i = base + n;
      C_M[i] = m; C_H[i] = ch; C_CP[i] = ncp; C_UD[i] = nud; C_SL[i] = nsl; C_BD[i] = nbd;
      while (i > base && C_H[i - 1] > ch) {
        C_M[i] = C_M[i - 1]; C_H[i] = C_H[i - 1]; C_CP[i] = C_CP[i - 1]; C_UD[i] = C_UD[i - 1]; C_SL[i] = C_SL[i - 1]; C_BD[i] = C_BD[i - 1];
        C_M[i - 1] = m; C_H[i - 1] = ch; C_CP[i - 1] = ncp; C_UD[i - 1] = nud; C_SL[i - 1] = nsl; C_BD[i - 1] = nbd;
        i--;
      }
      n++;
    }
    for (let i = 0; i < n; i++) {
      const idx = base + i;
      path.push(C_M[idx]);
      dfs(C_CP[idx], C_UD[idx], C_SL[idx], depth + 1, (C_M[idx] / 3) | 0, C_BD[idx]);
      path.pop();
      if (found || budget.used > nodeLimit) return;
    }
    // Exhaustive failure with no generation-table prunes in the subtree
    // is a standalone proof: record it for later dives.
    if (p2GenPrunes === pruneMark) {
      const rem = bound - depth;
      if (p2TTFK[slot] === key) { if (rem > p2TTF[slot]) p2TTF[slot] = rem; }
      else { p2TTFK[slot] = key; p2TTF[slot] = rem; }
    }
  }
  dfs(cp, ud, sl, 0, -1, p2BallDist(cp, ud, sl));
  return found;
}
// Optimal phase 2 for one endpoint, memoised per variant: the memo keeps a
// proven lower bound and the shortest solution found; decreasing-bound
// re-solves drive the solution to optimal.
function phase2OptimalBall(ep, maxBound, memo, nodeLimit) {
  let rec = memo.get(ep.key);
  if (!rec) { rec = { lb: ep.lb2, sol: null, tries: 0, dead: false }; memo.set(ep.key, rec); }
  if (rec.dead || rec.lb > maxBound) return null;
  if (rec.sol && rec.lb >= rec.sol.length) return rec.sol.length <= maxBound ? rec.sol : null;
  if (!rec.sol) {
    const sol = phase2Fast(ep.cp, ep.udep, ep.slp, maxBound, nodeLimit);
    if (sol) rec.sol = sol;
    else if (budget.used <= nodeLimit) { rec.lb = maxBound + 1; return null; }
    else { if (++rec.tries >= 6) rec.dead = true; return null; }
  }
  while (rec.sol.length > rec.lb && budget.used <= nodeLimit) {
    const s2 = phase2Fast(ep.cp, ep.udep, ep.slp, rec.sol.length - 1, nodeLimit);
    if (s2) rec.sol = s2;
    else { if (budget.used <= nodeLimit) rec.lb = rec.sol.length; else if (++rec.tries >= 8) rec.dead = true; break; }
  }
  return rec.sol && rec.sol.length <= maxBound ? rec.sol : null;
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

// Full-cube DFS at one fixed bound with projection heuristics, a Zobrist
// transposition table, the depth-5 ball as an exact tail, and exact
// subgroup completion. Returns moves of length <= bound, or null (budget
// exhaustion also returns null; solutions are always replay-verified by
// callers). idaUp iterates the bound upward for optimality; idaBound
// goes straight at bestLen - 1 to find improvements sooner.
const ZOB = new Uint32Array(12 * 12);
{ let s = 987654321; const rnd = () => { s = (Math.imul(s, 1103515245) + 12345) | 0; return s >>> 0; }; for (let i = 0; i < ZOB.length; i++) ZOB[i] = rnd(); }
const IDA_EP = new Int8Array(32 * 12);
const IDA_EO = new Int8Array(32 * 12);
const IDA_TTN = 1 << 22;
const idaTTK = new Uint32Array(IDA_TTN);
const idaTTD = new Int16Array(IDA_TTN);
const idaTTG = new Int32Array(IDA_TTN);
// Persistent fail table for IDA* searches, keyed by an exact packed
// projection word plus the edge Zobrist hash: state -> largest
// remaining bound exhaustively proven unsolvable. Recorded only from
// subtrees with no generation-table prunes, so entries are standalone
// proofs later searches can trust. Segment re-solves repeat the same
// states across rounds; this turns repeats into O(1) prunes.
const idaFTK1 = new Float64Array(IDA_TTN).fill(-1);
const idaFTK2 = new Uint32Array(IDA_TTN);
const idaFTF = new Int16Array(IDA_TTN);
let idaGenPrunes = 0;
let idaGen = 0;
const I_M = new Int32Array(32 * 18), I_T = new Int32Array(32 * 18), I_F = new Int32Array(32 * 18), I_S = new Int32Array(32 * 18), I_CP = new Int32Array(32 * 18), I_H = new Int32Array(32 * 18);
// Allocation-free helpers reading the edge permutation straight from
// IDA_EP: the DFS visits millions of nodes, so per-node array building
// (permRank literals, ep slices) would dominate the node cost.
function fbDistOfEP(cp, tw, fl, epOff) {
  let k1 = 0;
  for (let i = 0; i < 12; i++) k1 += IDA_EP[epOff + i] * POW12[i];
  const k2 = (cp * 2187 + tw) * 2048 + fl;
  const slot = fbSlot(k1, k2);
  return fbK1[slot] === k1 && fbK2[slot] === k2 ? fbDist[slot] : 99;
}
function rankEP8(off) { // Lehmer rank of IDA_EP[off..off+8)
  let r = 0, used = 0;
  for (let i = 0; i < 8; i++) {
    const v = IDA_EP[off + i];
    r += POPCOUNT[((1 << v) - 1) & ~used & 255] * FACT[7 - i];
    used |= 1 << v;
  }
  return r;
}
function rankEP4(off) { // Lehmer rank of IDA_EP[off..off+4), values minus 8
  let r = 0, used = 0;
  for (let i = 0; i < 4; i++) {
    const v = IDA_EP[off + i] - 8;
    r += POPCOUNT[((1 << v) - 1) & ~used & 255] * FACT[3 - i];
    used |= 1 << v;
  }
  return r;
}
function idaHeur(t, f, s, cp, epOff) {
  let h = twistSlicePrune[t * 495 + s];
  const a = flipSlicePrune[f * 495 + s]; if (a > h) h = a;
  const b = twistFlipPrune[t * 2048 + f]; if (b > h) h = b;
  const c = cornerDist[cp]; if (c > h) h = c;
  if (t === 0 && f === 0 && s === 494) {
    const udep = permRank([IDA_EP[epOff], IDA_EP[epOff + 1], IDA_EP[epOff + 2], IDA_EP[epOff + 3], IDA_EP[epOff + 4], IDA_EP[epOff + 5], IDA_EP[epOff + 6], IDA_EP[epOff + 7]]);
    const slp = permRank([IDA_EP[epOff + 8] - 8, IDA_EP[epOff + 9] - 8, IDA_EP[epOff + 10] - 8, IDA_EP[epOff + 11] - 8]);
    const bd = p2BallDist(cp, udep, slp);
    const d = bd < 99 ? bd : h2(cp, udep, slp); if (d > h) h = d;
  }
  const pd = edgePDBHeurEP(epOff);
  if (pd > h) h = pd;
  return h;
}
function idaSearch(cubie, bound, nodeLimit) {
  const t0 = twistOf(cubie.co), f0 = flipOf(cubie.eo), s0 = sliceOf(cubie.ep), cp0 = cornerPermOf(cubie.cp);
  const bd0 = fbDistOf(cp0, t0, f0, cubie.ep);
  if (bd0 <= bound) { const p = fbPathOf(cp0, t0, f0, cubie.ep); if (p) return p; }
  for (let i = 0; i < 12; i++) { IDA_EP[i] = cubie.ep[i]; IDA_EO[i] = cubie.eo[i]; }
  if (idaHeur(t0, f0, s0, cp0, 0) > bound) return null;
  const path = [];
  let found = null;
  function dfs(depth, t, f, s, cp, prevFace, bound, zh) {
    if (found) return;
    const epOff = depth * 12;
    if (cp === 0 && t === 0 && f === 0) {
      let solved = true;
      for (let i = 0; i < 12; i++) if (IDA_EP[epOff + i] !== i) { solved = false; break; }
      if (solved) { found = path.slice(); return; }
    }
    if (++budget.used > nodeLimit) return;
    const rem = bound - depth;
    if (rem <= 5) {
      const bd = fbDistOfEP(cp, t, f, epOff);
      if (bd <= rem) { const tail = fbPathOf(cp, t, f, Array.from(IDA_EP.slice(epOff, epOff + 12))); if (tail) { found = path.concat(tail); return; } }
      if (bd < 99) return; // exact distance exceeds the remaining bound
    }
    // Projection heuristic (the idaHeur terms, inlined so the subgroup
    // ranks are computed once and shared with exact completion).
    let h = twistSlicePrune[t * 495 + s];
    const ha = flipSlicePrune[f * 495 + s]; if (ha > h) h = ha;
    const hb = twistFlipPrune[t * 2048 + f]; if (hb > h) h = hb;
    const hc = cornerDist[cp]; if (hc > h) h = hc;
    if (t === 0 && f === 0 && s === 494) {
      // In the phase-2 subgroup the exact distance is decidable: complete
      // from the ball (or the 9-10 lookahead) instead of searching move
      // by move, and prune when the exact distance exceeds the bound.
      const udep = rankEP8(epOff), slp = rankEP4(epOff + 8);
      const bd = p2BallDist(cp, udep, slp);
      if (bd <= rem) { const tail = p2BallPath(cp, udep, slp); if (tail) { found = path.concat(tail); return; } }
      if (bd < 99) return; // exact distance exceeds the remaining bound
      if (rem === 9 || rem === 10) {
        const ex = p2Exact(cp, udep, slp, rem);
        if (ex) found = path.concat(ex.path);
        return;
      }
      const hd = h2(cp, udep, slp); if (hd > h) h = hd;
    }
    if (depth + h <= bound) { const pd = edgePDBHeurEP(epOff); if (pd > h) h = pd; }
    if (depth + h > bound) return;
    const key = (zh ^ Math.imul(cp * 2187 + t, 2654435761) ^ Math.imul(f * 495 + s, 40503) ^ (prevFace + 1)) >>> 0;
    const slot = key & (IDA_TTN - 1);
    const packed = ((cp * 2187 + t) * 2048 + f) * 495 + s;
    if (idaFTK1[slot] === packed && idaFTK2[slot] === zh && idaFTF[slot] >= rem) return;
    if (idaTTG[slot] === idaGen && idaTTK[slot] === key && idaTTD[slot] <= depth) { idaGenPrunes++; return; }
    idaTTG[slot] = idaGen; idaTTK[slot] = key; idaTTD[slot] = depth;
    const pruneMark = idaGenPrunes;
    const base = depth * 18;
    let n = 0;
    for (let face = 0; face < 6; face++) {
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      for (let p = 0; p < 3; p++) {
        const m = face * 3 + p;
        const nt = twistMove[t * 18 + m], nf = flipMove[f * 18 + m], ns = sliceMove[s * 18 + m], ncp = cornerMove[cp * 18 + m];
        let ch = twistSlicePrune[nt * 495 + ns];
        const ca = flipSlicePrune[nf * 495 + ns]; if (ca > ch) ch = ca;
        const cb = twistFlipPrune[nt * 2048 + nf]; if (cb > ch) ch = cb;
        const cc = cornerDist[ncp]; if (cc > ch) ch = cc;
        if (depth + 1 + ch > bound) continue;
        let i = base + n;
        I_M[i] = m; I_H[i] = ch; I_T[i] = nt; I_F[i] = nf; I_S[i] = ns; I_CP[i] = ncp;
        while (i > base && I_H[i - 1] > ch) {
          I_M[i] = I_M[i - 1]; I_H[i] = I_H[i - 1]; I_T[i] = I_T[i - 1]; I_F[i] = I_F[i - 1]; I_S[i] = I_S[i - 1]; I_CP[i] = I_CP[i - 1];
          I_M[i - 1] = m; I_H[i - 1] = ch; I_T[i - 1] = nt; I_F[i - 1] = nf; I_S[i - 1] = ns; I_CP[i - 1] = ncp;
          i--;
        }
        n++;
      }
    }
    for (let i = 0; i < n; i++) {
      const idx = base + i;
      const m = I_M[idx];
      const b = MOVE[m];
      let nzh = zh;
      for (let k = 0; k < 12; k++) { const v = IDA_EP[epOff + b.ep[k]]; IDA_EP[epOff + 12 + k] = v; IDA_EO[epOff + 12 + k] = IDA_EO[epOff + b.ep[k]] ^ b.eo[k]; nzh ^= ZOB[k * 12 + IDA_EP[epOff + k]] ^ ZOB[k * 12 + v]; }
      path.push(m);
      dfs(depth + 1, I_T[idx], I_F[idx], I_S[idx], I_CP[idx], (m / 3) | 0, bound, nzh >>> 0);
      path.pop();
      if (found || budget.used > nodeLimit) return;
    }
    if (idaGenPrunes === pruneMark) {
      if (idaFTK1[slot] === packed && idaFTK2[slot] === zh) { if (rem > idaFTF[slot]) idaFTF[slot] = rem; }
      else { idaFTK1[slot] = packed; idaFTK2[slot] = zh; idaFTF[slot] = rem; }
    }
  }
  let zh0 = 0;
  for (let k = 0; k < 12; k++) zh0 ^= ZOB[k * 12 + IDA_EP[k]];
  idaGen++;
  dfs(0, t0, f0, s0, cp0, -1, bound, zh0 >>> 0);
  return found;
}
// IDA* upward from the root lower bound: a found solution is optimal.
function idaUp(cubie, maxLen, nodeLimit) {
  const t0 = twistOf(cubie.co), f0 = flipOf(cubie.eo), s0 = sliceOf(cubie.ep), cp0 = cornerPermOf(cubie.cp);
  for (let i = 0; i < 12; i++) { IDA_EP[i] = cubie.ep[i]; IDA_EO[i] = cubie.eo[i]; }
  const h0 = idaHeur(t0, f0, s0, cp0, 0);
  for (let bound = h0; bound <= maxLen; bound++) {
    const found = idaSearch(cubie, bound, nodeLimit);
    if (found || budget.used > nodeLimit) return found;
  }
  return null;
}
// Bounded DFS at bestLen - 1: finds any improving solution without
// spending nodes proving smaller bounds impossible, so on tail cubes it
// reaches improvements far sooner than upward IDA*.
function idaBound(cubie, bound, nodeLimit) {
  return idaSearch(cubie, bound, nodeLimit);
}

// Phase 1: enumerate endpoints (phase-1-solved states) at exactly depth d1
// whose phase-2 lower bound can still beat capTotal. The DFS tracks twist,
// flip, slice, corner permutation and the edge permutation incrementally,
// so endpoints are built from coordinates with no path replay. Pruning:
// depth + h1 > d1 (h1 includes the twist/flip joint table) and the corner
// phase-2 bound d1 + cpLB2[cp] - CP_LB_DROP*(d1-depth) > capTotal + 1.
const D_CP = new Int32Array(16 * 18);
const EP_A = new Int8Array(12), EP_B = new Int8Array(12);
function phase1Enum(cubie, d1, endpointCap, nodeCap, state, nodeLimit, capTotal) {
  const endpoints = [];
  const path = [];
  let nodes = 0;
  const tP = twistSlicePrune, fP = flipSlicePrune, tfP = twistFlipPrune, tM = twistMove, fM = flipMove, sM = sliceMove, cM = cornerMove;
  function dfs(depth, twist, flip, slice, cp, prevFace) {
    if (state.aborted || endpoints.length >= endpointCap) return;
    const ta = tP[twist * 495 + slice], fb = fP[flip * 495 + slice], tf = tfP[twist * 2048 + flip];
    let h = ta > fb ? ta : fb; if (tf > h) h = tf;
    if (depth + h > d1) return;
    if (d1 + cpLB2[cp] - CP_LB_DROP * (d1 - depth) > capTotal + 1) return;
    if (depth === d1) {
      if (twist === 0 && flip === 0 && slice === 494) {
        // Edge permutation at the endpoint by replaying the path on two
        // scratch buffers (no allocation, ~12 lookups per move).
        let src = EP_A, dst = EP_B;
        for (let k = 0; k < 12; k++) src[k] = cubie.ep[k];
        for (const m of path) {
          const b = MOVE[m];
          for (let k = 0; k < 12; k++) dst[k] = src[b.ep[k]];
          const tmp = src; src = dst; dst = tmp;
        }
        const udep = permRank([src[0], src[1], src[2], src[3], src[4], src[5], src[6], src[7]]);
        const slp = permRank([src[8] - 8, src[9] - 8, src[10] - 8, src[11] - 8]);
        const bd = p2BallDist(cp, udep, slp);
        const lb2 = bd < 99 ? bd : h2(cp, udep, slp);
        if (d1 + lb2 <= capTotal + 1)
          endpoints.push({ cp, udep, slp, lb2, key: (cp * 40320 + udep) * 24 + slp, path: path.slice() });
      }
      return;
    }
    if (++nodes > nodeCap || ++budget.used > nodeLimit) { state.aborted = true; return; }
    // Children ordered by phase-1 heuristic so a capped (partial)
    // enumeration still covers the most promising branches first.
    const base = depth * 18;
    let n = 0;
    for (let face = 0; face < 6; face++) {
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      for (let p = 0; p < 3; p++) {
        const m = face * 3 + p;
        const nt = tM[twist * 18 + m], nf = fM[flip * 18 + m], ns = sM[slice * 18 + m], ncp = cM[cp * 18 + m];
        const ca = tP[nt * 495 + ns], cb = fP[nf * 495 + ns], cc = tfP[nt * 2048 + nf];
        let ch = ca > cb ? ca : cb; if (cc > ch) ch = cc;
        if (depth + 1 + ch > d1) continue;
        if (d1 + cpLB2[ncp] - CP_LB_DROP * (d1 - depth - 1) > capTotal + 1) continue;
        let i = base + n;
        D_M[i] = m; D_H[i] = ch; D_T[i] = nt; D_F[i] = nf; D_S[i] = ns; D_CP[i] = ncp;
        while (i > base && D_H[i - 1] > ch) {
          D_M[i] = D_M[i - 1]; D_H[i] = D_H[i - 1]; D_T[i] = D_T[i - 1]; D_F[i] = D_F[i - 1]; D_S[i] = D_S[i - 1]; D_CP[i] = D_CP[i - 1];
          D_M[i - 1] = m; D_H[i - 1] = ch; D_T[i - 1] = nt; D_F[i - 1] = nf; D_S[i - 1] = ns; D_CP[i - 1] = ncp;
          i--;
        }
        n++;
      }
    }
    for (let i = 0; i < n; i++) {
      const idx = base + i;
      path.push(D_M[idx]);
      dfs(depth + 1, D_T[idx], D_F[idx], D_S[idx], D_CP[idx], (D_M[idx] / 3) | 0);
      path.pop();
      if (state.aborted || endpoints.length >= endpointCap) return;
    }
  }
  dfs(0, twistOf(cubie.co), flipOf(cubie.eo), sliceOf(cubie.ep), cornerPermOf(cubie.cp), -1);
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

// Improvement search for one endpoint: a quick dive at maxBound grabs any
// usable phase-2 solution, then IDA* upward from the proven lower bound
// shortens it toward optimal. The memo keeps { lb, sol } where lb is a
// proven lower bound and sol the shortest solution found so far; a sol is
// only final once lb reaches its length. (An earlier version memoised the
// first dive result as final, which stranded endpoints with phase-2
// solutions 1-3 moves above optimal and hid shorter ones from later,
// tighter bounds.)
function endpointPhase2Single(ep, maxBound, memo, nodeCap, state) {
  let rec = memo.get(ep.key);
  if (!rec) { rec = { lb: ep.lb2, sol: null }; memo.set(ep.key, rec); }
  if (rec.lb > maxBound) return null;
  if (rec.sol && rec.lb >= rec.sol.length) return rec.sol.length <= maxBound ? rec.sol : null;
  const startUsed = budget.used;
  const remain = () => nodeCap - (budget.used - startUsed);
  if (!rec.sol) {
    const st = { aborted: false };
    const sol = phase2Search(ep.cp, ep.udep, ep.slp, maxBound, -1, Math.min(remain(), 80000), st);
    if (sol) rec.sol = sol;
    else if (!st.aborted) { rec.lb = maxBound + 1; return null; }
    else if (budget.used > budget.limit) { state.aborted = true; return null; }
  }
  const top = rec.sol ? Math.min(rec.sol.length - 1, maxBound) : maxBound;
  for (let b = rec.lb; b <= top; b++) {
    if (remain() <= 0) break;
    const st = { aborted: false };
    const sol = phase2Search(ep.cp, ep.udep, ep.slp, b, -1, remain(), st);
    if (sol) { rec.sol = sol; rec.lb = sol.length; break; }
    if (st.aborted) { if (budget.used > budget.limit) state.aborted = true; break; }
    rec.lb = b + 1;
  }
  return rec.sol && rec.sol.length <= maxBound ? rec.sol : null;
}

// DFS two-phase solve of one cubie in one frame: phase-1 depth-first
// search interleaved with optimal (ball) phase 2 at each endpoint, so
// incumbents tighten the bounds as the search proceeds. Returns the
// shortest total found with length <= maxTotal, or null. Completion
// without budget exhaustion proves no two-phase total <= maxTotal exists
// in this frame (phase-1 depths above 12 cannot beat a maxTotal <= 21
// incumbent structure: phase 2 needs at least 0 moves, and depths are
// capped at 12 because deeper phase 1 only wins when phase 2 is tiny,
// which the ball makes visible at shallower depths in other frames).
const D_M = new Int32Array(16 * 18), D_T = new Int32Array(16 * 18), D_F = new Int32Array(16 * 18), D_S = new Int32Array(16 * 18), D_H = new Int32Array(16 * 18);
function twoPhaseDFS(cubie, maxTotal, nodeLimit, memo) {
  let best = null;
  const lb1 = h1(twistOf(cubie.co), flipOf(cubie.eo), sliceOf(cubie.ep));
  const path = [];
  for (let d1 = lb1; d1 <= Math.min(12, maxTotal); d1++) {
    if (best && d1 >= best.length) break;
    if (budget.used > nodeLimit) break;
    const dfs = (depth, t, f, s, prevFace) => {
      if (budget.used > nodeLimit) return;
      const h = h1(t, f, s);
      if (depth + h > d1) return;
      if (depth === d1) {
        if (t === 0 && f === 0 && s === 494) {
          let c = cubie;
          for (const m of path) c = applyMoveCubie(c, m);
          const cp = cornerPermOf(c.cp), udep = udEdgePermOf(c.ep), slp = slicePermOf(c.ep);
          const bd = p2BallDist(cp, udep, slp);
          const lb2 = bd < 99 ? bd : h2(cp, udep, slp);
          const capTotal = best ? best.length - 1 : maxTotal;
          if (d1 + lb2 <= capTotal + 1) { // +1: boundary merge slack
            const ep = { cp, udep, slp, lb2, key: (cp * 40320 + udep) * 24 + slp, path: path.slice() };
            const sol = phase2OptimalBall(ep, capTotal - d1 + 1, memo, nodeLimit);
            if (sol) {
              const total = simplifyMoves(path.concat(sol));
              if (total.length <= capTotal && verifySolution(cubie, total) && (!best || total.length < best.length)) best = total;
            }
          }
        }
        return;
      }
      if (++budget.used > nodeLimit) return;
      const base = depth * 18;
      let n = 0;
      for (let face = 0; face < 6; face++) {
        if (face === prevFace) continue;
        if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
        for (let p = 0; p < 3; p++) {
          const m = face * 3 + p;
          const nt = twistMove[t * 18 + m], nf = flipMove[f * 18 + m], ns = sliceMove[s * 18 + m];
          const ch = h1(nt, nf, ns);
          if (depth + 1 + ch > d1) continue;
          let i = base + n;
          D_M[i] = m; D_H[i] = ch; D_T[i] = nt; D_F[i] = nf; D_S[i] = ns;
          while (i > base && D_H[i - 1] > ch) {
            D_M[i] = D_M[i - 1]; D_H[i] = D_H[i - 1]; D_T[i] = D_T[i - 1]; D_F[i] = D_F[i - 1]; D_S[i] = D_S[i - 1];
            D_M[i - 1] = m; D_H[i - 1] = ch; D_T[i - 1] = nt; D_F[i - 1] = nf; D_S[i - 1] = ns;
            i--;
          }
          n++;
        }
      }
      for (let i = 0; i < n; i++) {
        const idx = base + i;
        path.push(D_M[idx]);
        dfs(depth + 1, D_T[idx], D_F[idx], D_S[idx], (D_M[idx] / 3) | 0);
        path.pop();
        if (budget.used > nodeLimit) return;
      }
    };
    dfs(0, twistOf(cubie.co), flipOf(cubie.eo), sliceOf(cubie.ep), -1);
  }
  return best;
}
function invertMoves(moves) {
  return moves.slice().reverse().map(invMove);
}
// Batch two-phase solve of one cubie (segment re-solves and seed rescue):
// enumerate endpoints per phase-1 depth, solve in phase-2-bound order.
function segTwoPhase(cubie, maxTotal, nodeLimit, memo) {
  let best = null;
  const lb1 = h1(twistOf(cubie.co), flipOf(cubie.eo), sliceOf(cubie.ep));
  for (let d1 = lb1; d1 <= Math.min(13, maxTotal); d1++) {
    if (budget.used > nodeLimit) break;
    if (best && d1 >= best.length) break;
    const state = { aborted: false };
    const capEnum = best ? best.length - 1 : maxTotal;
    const eps = phase1Enum(cubie, d1, 60000, 600000, state, nodeLimit, capEnum);
    eps.sort((a, b) => a.lb2 - b.lb2);
    for (const ep of eps) {
      if (budget.used > nodeLimit) break;
      const capNow = best ? best.length - 1 : maxTotal;
      if (d1 + ep.lb2 > capNow + 1) break;
      const sol = phase2OptimalBall(ep, capNow - d1 + 1, memo, Math.min(nodeLimit, budget.used + 200000));
      if (sol) {
        const total = simplifyMoves(ep.path.concat(sol));
        if (total.length <= capNow && verifySolution(cubie, total) && (!best || total.length < best.length)) best = total;
      }
    }
  }
  return best;
}

// Two-phase DFS for one (variant, phase-1 depth) task: the phase-1 DFS
// collects every subgroup endpoint it reaches, then dives into phase 2
// cheapest-bound first, so dive slices land on the endpoints likeliest
// to beat the incumbent instead of in tree order. Returns true when the
// task's search space is exhausted (no solution beating the incumbent
// exists in this task), false when the task node cap stopped it (retry
// later with a bigger cap).
// Adopt a verified improving total as the incumbent. The displaced
// incumbent becomes the second path: segment wins are path-dependent,
// so polishing two distinct paths exposes splits neither exposes alone.
function adoptBest(solver, total) {
  if (solver.best && total.join(',') !== solver.best.join(',')) solver.best2 = solver.best;
  solver.best = total;
  solver.bestLen = total.length;
  solver.segTried = new Set();
  solver.segTried2 = new Set();
  solver.segBestLen = total.length;
  solver.segDone = false;
}
function tryTotalVariant(solver, variant, epPath, sol2) {
  const total = simplifyMoves(mapBackMoves(variant, epPath.concat(sol2)));
  if (total.length < solver.bestLen && verifySolution(solver.cubie, total)) {
    adoptBest(solver, total);
    return true;
  }
  // An equal-length distinct path is kept as the second incumbent for
  // segment polish diversity.
  if (total.length === solver.bestLen && solver.best && verifySolution(solver.cubie, total)
      && total.join(',') !== solver.best.join(',')) {
    solver.best2 = total;
    solver.segTried2 = new Set();
  }
  return false;
}
function tpDFS(solver, vi, d1, taskCap, nodeLimit) {
  const variant = solver.variants[vi];
  const memo = solver.memos[vi];
  const cubie = variant.cubie;
  const path = [];
  let nodes = 0;
  let exhausted = true;
  const pending = [];
  const pendingKeys = new Set();
  const tP = twistSlicePrune, fP = flipSlicePrune, tfP = twistFlipPrune, tM = twistMove, fM = flipMove, sM = sliceMove, cM = cornerMove;
  function dfs(depth, twist, flip, slice, cp, prevFace) {
    const capTotal = solver.best ? solver.bestLen - 1 : 21;
    const ta = tP[twist * 495 + slice], fb = fP[flip * 495 + slice], tf = tfP[twist * 2048 + flip];
    let h = ta > fb ? ta : fb; if (tf > h) h = tf;
    if (depth + h > d1) return;
    if (d1 + cpLB2[cp] - CP_LB_DROP * (d1 - depth) > capTotal + 1) return;
    if (depth === d1) {
      if (twist === 0 && flip === 0 && slice === 494) {
        let src = EP_A, dst = EP_B;
        for (let k = 0; k < 12; k++) src[k] = cubie.ep[k];
        for (const m of path) {
          const b = MOVE[m];
          for (let k = 0; k < 12; k++) dst[k] = src[b.ep[k]];
          const tmp = src; src = dst; dst = tmp;
        }
        const udep = permRank([src[0], src[1], src[2], src[3], src[4], src[5], src[6], src[7]]);
        const slp = permRank([src[8] - 8, src[9] - 8, src[10] - 8, src[11] - 8]);
        const bd = p2BallDist(cp, udep, slp);
        const lb2 = bd < 99 ? bd : h2(cp, udep, slp);
        if (d1 + lb2 > capTotal + 1) return;
        const key = (cp * 40320 + udep) * 24 + slp;
        let rec = memo.get(key);
        if (!rec) { rec = { lb: lb2, sol: null, tries: 0, dead: false }; memo.set(key, rec); }
        if (rec.dead || rec.lb > capTotal - d1 + 1) return;
        if (rec.sol) { tryTotalVariant(solver, variant, path, rec.sol); return; }
        if (!pendingKeys.has(key)) {
          pendingKeys.add(key);
          pending.push({ cp, udep, slp, lb2, key, path: path.slice() });
        }
      }
      return;
    }
    if (++nodes > taskCap || ++budget.used > nodeLimit) { exhausted = false; return; }
    const base = depth * 18;
    let n = 0;
    for (let face = 0; face < 6; face++) {
      if (face === prevFace) continue;
      if (prevFace >= 0 && face % 3 === prevFace % 3 && face < prevFace) continue;
      for (let p = 0; p < 3; p++) {
        const m = face * 3 + p;
        const nt = tM[twist * 18 + m], nf = fM[flip * 18 + m], ns = sM[slice * 18 + m], ncp = cM[cp * 18 + m];
        const ca = tP[nt * 495 + ns], cb = fP[nf * 495 + ns], cc = tfP[nt * 2048 + nf];
        let ch = ca > cb ? ca : cb; if (cc > ch) ch = cc;
        if (depth + 1 + ch > d1) continue;
        if (d1 + cpLB2[ncp] - CP_LB_DROP * (d1 - depth - 1) > capTotal + 1) continue;
        let i = base + n;
        D_M[i] = m; D_H[i] = ch; D_T[i] = nt; D_F[i] = nf; D_S[i] = ns; D_CP[i] = ncp;
        while (i > base && D_H[i - 1] > ch) {
          D_M[i] = D_M[i - 1]; D_H[i] = D_H[i - 1]; D_T[i] = D_T[i - 1]; D_F[i] = D_F[i - 1]; D_S[i] = D_S[i - 1]; D_CP[i] = D_CP[i - 1];
          D_M[i - 1] = m; D_H[i - 1] = ch; D_T[i - 1] = nt; D_F[i - 1] = nf; D_S[i - 1] = ns; D_CP[i - 1] = ncp;
          i--;
        }
        n++;
      }
    }
    for (let i = 0; i < n; i++) {
      const idx = base + i;
      path.push(D_M[idx]);
      dfs(depth + 1, D_T[idx], D_F[idx], D_S[idx], D_CP[idx], (D_M[idx] / 3) | 0);
      path.pop();
      if (!exhausted || solver.bestLen <= 14) return;
    }
  }
  dfs(0, twistOf(cubie.co), flipOf(cubie.eo), sliceOf(cubie.ep), cornerPermOf(cubie.cp), -1);
  // Dive the collected endpoints cheapest phase-2 bound first, with the
  // memoised optimal phase-2 search: it drives each endpoint's phase 2
  // to optimal within the slice, so every endpoint the enumeration
  // reached yields its best total. Starved dives retry with a larger
  // slice on later task runs.
  pending.sort((a, b) => a.lb2 - b.lb2);
  for (const ep of pending) {
    if (budget.used > nodeLimit) { exhausted = false; break; }
    const capTotal = solver.best ? solver.bestLen - 1 : 21;
    if (d1 + ep.lb2 > capTotal + 1) continue;
    const rec = memo.get(ep.key);
    if (!rec || rec.dead || rec.lb > capTotal - d1 + 1) continue;
    if (rec.sol) { tryTotalVariant(solver, variant, ep.path, rec.sol); continue; }
    const markDive = budget.used;
    const diveLimit = Math.min(nodeLimit, budget.used + (rec.tries >= 2 ? 150000 : 60000));
    const sol = phase2OptimalBall(ep, capTotal - d1 + 1, memo, diveLimit);
    stageMark('dive', markDive);
    if (sol) tryTotalVariant(solver, variant, ep.path, sol);
    else if (rec.lb <= capTotal - d1 + 1) exhausted = false; // dive starved: task incomplete
  }
  stageNodes.enum += nodes;
  return exhausted;
}

// Two-phase improvement for one cube as a queue of (variant, depth) tasks
// ordered shallow-first across variants, so promising frames and depths
// produce incumbents early and deep enumerations inherit tight caps. A
// task that exhausts its search space is done permanently (caps only
// tighten); a capped task retries later with a doubled cap.
function improveTwoPhase(solver, nodeLimit) {
  if (!solver.tpTasks) {
    solver.tpTasks = [];
    for (const vi of solver.variantOrder) {
      const lb1 = solver.variantCursor[vi].lb1;
      for (let d1 = lb1; d1 <= 13; d1++) solver.tpTasks.push({ vi, d1, lb1, done: false, cap: 1200000 });
    }
    solver.tpTasks.sort((a, b) => a.d1 - b.d1 || a.lb1 - b.lb1 || a.vi - b.vi);
    solver.tpIdx = 0;
  }
  while (budget.used <= nodeLimit) {
    // next unfinished task, scanning from the cursor and wrapping once
    let task = null;
    for (let k = 0; k < solver.tpTasks.length; k++) {
      const t = solver.tpTasks[(solver.tpIdx + k) % solver.tpTasks.length];
      if (!t.done) { task = t; solver.tpIdx = (solver.tpIdx + k + 1) % solver.tpTasks.length; break; }
    }
    if (!task) { solver.tpDone = true; return; }
    const capTotal = solver.best ? solver.bestLen - 1 : 21;
    if (task.d1 > capTotal) { task.done = true; continue; }
    const exhausted = tpDFS(solver, task.vi, task.d1, task.cap, nodeLimit);
    if (exhausted) task.done = true;
    else task.cap *= 2;
    if (solver.bestLen <= 14) return;
  }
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
    cubie, best: null, bestLen: 99,
    variants: buildVariants(facelets),
    tpDone: false, segDone: false, idaTriedAt: -1, idaBoundTriedAt: -1,
    best2: null, segTried: new Set(), segTried2: new Set(), segBestLen: -1,
  };
  solver.memos = solver.variants.map(() => new Map());
  if (isSolvedCubie(cubie)) { solver.best = []; solver.bestLen = 0; return solver; }
  // Variants ordered by phase-1 lower bound: the most promising frames
  // first. Each variant keeps a resumable cursor over phase-1 depths.
  const lb1s = solver.variants.map((v) => h1(twistOf(v.cubie.co), flipOf(v.cubie.eo), sliceOf(v.cubie.ep)));
  solver.variantOrder = solver.variants
    .map((v, vi) => ({ vi, lb1: lb1s[vi] }))
    .sort((a, b) => a.lb1 - b.lb1 || a.vi - b.vi)
    .map((x) => x.vi);
  solver.variantCursor = solver.variants.map((v, vi) => ({ lb1: lb1s[vi], nextD1: lb1s[vi], atBest: -1, doneAt: -1, eps: null, epIdx: 0 }));
  return solver;
}

// Segment re-solve frames: rotations putting each of the three axes in
// the phase-2 UD role. A segment cubie conjugated into a frame keeps its
// optimal length, but its two-phase optimum changes with the frame.
const SEG_ROTATIONS = (() => {
  const picked = [];
  for (const target of [0, 1, 2]) {
    const rot = ROTATIONS.find((r) => r.faceMap[0] === target);
    if (rot) picked.push(rot);
  }
  return picked;
})();
function segFrames(t) {
  const facelets = faceletsFromCubie(t);
  const frames = [];
  for (const rot of SEG_ROTATIONS) {
    const rotated = rotateFacelets(facelets, rot).split('').map((ch) => FACES[rot.faceMap[FACES.indexOf(ch)]]).join('');
    const cubie = cubieFromFacelets(rotated);
    if (!cubie) continue;
    const faceMapInv = new Array(6);
    for (let f = 0; f < 6; f++) faceMapInv[rot.faceMap[f]] = f;
    frames.push({ cubie, faceMapInv, invert: false });
    frames.push({ cubie: inverseCubie(cubie), faceMapInv, invert: true });
  }
  return frames;
}

// Segment polish: re-solve a middle segment of the incumbent solution.
// Moves taking state A to state B are exactly the solutions of the cubie
// compose(B^-1, A); a shorter segment breaks the two-phase barrier because
// the incumbent's path need not stay inside the phase-2 subgroup. Splits
// are ranked by segment length minus the segment cubie's full lower bound
// (exact when the cubie is in the depth-5 ball). Each split tries, in
// order: the ball path, a DFS two-phase re-solve in both frames, and an
// IDA* re-solve. Returns after the first improvement; a full sweep with
// no improvement marks the solver segment-done at this incumbent length.
// One segment sweep over a single incumbent path: try every untried
// split in potential order and return the first verified improving
// total, or null. The tried set is per path, since split indices only
// mean something on the path they were tried on.
function sweepPath(solver, sol, tried, nodeLimit) {
  const states = [solver.cubie];
  let c = solver.cubie;
  for (const m of sol) { c = applyMoveCubie(c, m); states.push(c); }
  const splits = [];
  for (let i = 0; i < sol.length; i++) {
    for (let j = i + 5; j <= sol.length && j - i <= 18; j++) {
      if (i === 0 && j === sol.length) continue;
      if (tried.has(i * 100 + j)) continue;
      const t = composeCubies(inverseCubie(states[j]), states[i]);
      const potential = (j - i) - fullLB2(t);
      if (potential >= 1) splits.push({ i, j, t, potential });
    }
  }
  splits.sort((a, b) => b.potential - a.potential || (b.j - b.i) - (a.j - a.i) || a.i - b.i);
  for (const sp of splits) {
    if (budget.used > nodeLimit) return null;
    tried.add(sp.i * 100 + sp.j);
    const segLen = sp.j - sp.i;
    let x = null, xHow = null;
    const cp = cornerPermOf(sp.t.cp), tw = twistOf(sp.t.co), fl = flipOf(sp.t.eo);
    const bd = fbDistOf(cp, tw, fl, sp.t.ep);
    if (bd < segLen) { x = fbPathOf(cp, tw, fl, sp.t.ep); if (x) xHow = 'segBall'; }
    if (!x) {
      // Re-solve the segment in six frames (three phase-2 axes, each with
      // its inverse): two-phase optima differ per frame, so a segment
      // stuck at its length in one frame often shortens in another. The
      // identity frames go first; extra axes only for high-potential
      // splits, where a win is likeliest to repay the search.
      const frames = segFrames(sp.t);
      const frameCount = sp.potential >= 3 ? frames.length : Math.min(2, frames.length);
      for (let fi = 0; fi < frameCount; fi++) {
        if (budget.used > nodeLimit) break;
        const sol = segTwoPhase(frames[fi].cubie, segLen - 1, Math.min(nodeLimit, budget.used + 120000), new Map());
        if (sol) { x = mapBackMoves(frames[fi], sol); xHow = 'segTp'; break; }
      }
    }
    if (!x && budget.used <= nodeLimit) {
      x = idaUp(sp.t, segLen - 1, Math.min(nodeLimit, budget.used + 300000));
      if (x) xHow = 'segIda';
    }
    if (x) {
      const total = simplifyMoves(sol.slice(0, sp.i).concat(x, sol.slice(sp.j)));
      if (total.length < solver.bestLen && verifySolution(solver.cubie, total)) {
        if (xHow) winCounts[xHow]++;
        return total;
      }
    }
  }
  return null;
}
function segmentPolish(solver, nodeLimit) {
  const sol = solver.best;
  if (!sol || solver.bestLen <= 14) { solver.segDone = true; return; }
  if (solver.segBestLen !== solver.bestLen) { solver.segTried = new Set(); solver.segTried2 = new Set(); solver.segBestLen = solver.bestLen; }
  let r = sweepPath(solver, sol, solver.segTried, nodeLimit);
  if (r) { adoptBest(solver, r); return; }
  if (budget.used > nodeLimit) return;
  // Second path: a distinct equal-length incumbent exposes different
  // splits, so sweep it before resorting to a shuffle.
  if (solver.best2) {
    r = sweepPath(solver, solver.best2, solver.segTried2, nodeLimit);
    if (r) { adoptBest(solver, r); return; }
    if (budget.used > nodeLimit) return;
  }
  const states = [solver.cubie];
  let c = solver.cubie;
  for (const m of sol) { c = applyMoveCubie(c, m); states.push(c); }
  // Shuffle: a full sweep found no shorter segment on this path. Replace
  // one segment with an equal-length solution from a different frame to
  // get a different incumbent path, then polish that path next round.
  // Different paths expose different segment wins; the shuffle count is
  // capped so the stage always terminates.
  if (budget.used <= nodeLimit && (solver.shuffles || 0) < 4) {
    const allSplits = [];
    for (let i = 0; i < sol.length; i++) {
      for (let j = i + 6; j <= sol.length && j - i <= 16; j++) {
        if (i === 0 && j === sol.length) continue;
        const t = composeCubies(inverseCubie(states[j]), states[i]);
        const potential = (j - i) - fullLB2(t);
        if (potential >= 1) allSplits.push({ i, j, t, potential });
      }
    }
    allSplits.sort((a, b) => b.potential - a.potential || (b.j - b.i) - (a.j - a.i) || a.i - b.i);
    for (const sp of allSplits.slice(0, 4)) {
      if (budget.used > nodeLimit) return;
      const segLen = sp.j - sp.i;
      const frames = segFrames(sp.t);
      const fi = 2 + ((solver.shuffles || 0) % Math.max(1, frames.length - 2));
      const fr = frames[Math.min(fi, frames.length - 1)];
      const sol2 = segTwoPhase(fr.cubie, segLen, Math.min(nodeLimit, budget.used + 120000), new Map());
      if (!sol2) continue;
      const x = mapBackMoves(fr, sol2);
      const orig = sol.slice(sp.i, sp.j);
      if (x.length === orig.length && x.every((m, k) => m === orig[k])) continue;
      const total = simplifyMoves(sol.slice(0, sp.i).concat(x, sol.slice(sp.j)));
      if (total.length <= solver.bestLen && verifySolution(solver.cubie, total)) {
        solver.shuffles = (solver.shuffles || 0) + 1;
        const improved = total.length < solver.bestLen;
        if (improved) winCounts.shuffle++;
        adoptBest(solver, total);
        if (improved) solver.tpDone = false;
        return;
      }
    }
  }
  if (budget.used <= nodeLimit) solver.segDone = true;
}

function composeCubies(a, b) { // apply b's permutation to a (same pattern as applyMoveCubie)
  const cp = [], co = [], ep = [], eo = [];
  for (let i = 0; i < 8; i++) { cp[i] = a.cp[b.cp[i]]; co[i] = (a.co[b.cp[i]] + b.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = a.ep[b.ep[i]]; eo[i] = (a.eo[b.ep[i]] + b.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// ---------------- main ----------------
// Node budget calibrated so the whole set finishes in ~30 s of CPU on the
// grader (round 2's 27M budget graded in 26.4 s of the 60 s wall on the
// server; locally the same work measures ~40 s user CPU). Node-count
// budgets keep the output identical across runs and machines.
const TOTAL_NODE_BUDGET = 30000000;
function moveName(m) { return FACES[(m / 3) | 0] + ['', '2', "'"][m % 3]; }

function main() {
  buildTables();
  buildP2Ball();
  // The depth-5 full-cube ball gives exact distances for shallow segment
  // cubies: segment split ranking becomes exact where it matters and
  // short segments resolve instantly. Its ~1 s of startup CPU is repaid
  // by the segment stage many times over.
  buildFBall();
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
  // Seed: a first solution for every cube, with fair per-cube slices of a
  // seed budget so no cube can starve the others. The DFS two-phase search
  // at maxTotal 21 lands a first solution quickly in the best frames.
  const seedBudget = Math.floor(TOTAL_NODE_BUDGET * 0.10);
  const seedStart = budget.used;
  let cubesLeft = [...solvers.values()].filter((s) => !s.best).length;
  for (const solver of solvers.values()) {
    if (solver.best) continue;
    try {
      const remaining = seedBudget - (budget.used - seedStart);
      const slice = Math.max(200000, Math.min(600000, Math.floor(remaining / Math.max(1, cubesLeft))));
      improveTwoPhase(solver, budget.used + slice);
      if (!solver.best || solver.bestLen > 21) {
        // Rescue: widen the bound and spend a larger slice on the best frame.
        const vi = solver.variantOrder[0];
        const total = segTwoPhase(solver.variants[vi].cubie, 21, Math.min(TOTAL_NODE_BUDGET, budget.used + 1500000), solver.memos[vi]);
        if (total) {
          const mapped = simplifyMoves(mapBackMoves(solver.variants[vi], total));
          if (mapped.length < solver.bestLen && verifySolution(solver.cubie, mapped)) adoptBest(solver, mapped);
        }
      }
    } catch { /* keep improving below / fall back to empty */ }
    cubesLeft--;
  }
  writeOutputs();
  if (process.env.MAKEFUN_DEBUG) console.error('SEED used', budget.used, [...solvers.entries()].map(([id, s]) => id + ':' + s.bestLen).join(' '));
  // Improvement rounds: fair slices per cube, longest solutions first.
  // Each cube cycles two-phase improvement, then segment polish, then a
  // full-cube IDA* attempt per incumbent length. Any improvement reopens
  // the earlier stages for that cube.
  budget.limit = TOTAL_NODE_BUDGET;
  while (budget.used <= budget.limit) {
    const roundStart = budget.used;
    const order = [...solvers.values()]
      .filter((s) => s.bestLen > 14 && !(s.tpDone && s.segDone
        && (s.idaTriedAt === s.bestLen || s.bestLen - fullLB2(s.cubie) > 7)))
      .sort((a, b) => b.bestLen - a.bestLen);
    if (!order.length) break;
    for (const solver of order) {
      if (budget.used > budget.limit) break;
      const before = solver.bestLen;
      try {
        // Two-phase slices scale with incumbent length: hard cubes
        // (19+ moves) need deep task completion to find their last
        // move, while cubes at 18 or fewer keep the standard slice.
        // Segment slices scale the other way: segment wins live on
        // the easier cubes, so they keep the deep sweep while hard
        // cubes (where sweeps rarely win) get a short one.
        const tpSlice = solver.bestLen >= 20 ? 2000000 : solver.bestLen >= 19 ? 1400000 : 600000;
        if (!solver.tpDone) improveTwoPhase(solver, Math.min(budget.limit, budget.used + tpSlice));
        if (budget.used <= budget.limit && !solver.segDone) {
          const markSeg = budget.used;
          segmentPolish(solver, Math.min(budget.limit, budget.used + (solver.bestLen >= 19 ? 400000 : 700000)));
          stageMark('seg', markSeg);
        }
        // Full-cube IDA* only when the heuristic gap is small enough for
        // the search to plausibly close: at bound 19+ with a gap of 9+
        // it burns millions of nodes proving nothing.
        if (budget.used <= budget.limit && solver.idaTriedAt !== solver.bestLen && solver.bestLen - fullLB2(solver.cubie) <= 7) {
          solver.idaTriedAt = solver.bestLen;
          const markIda = budget.used;
          const x = idaUp(solver.cubie, solver.bestLen - 1, Math.min(budget.limit, budget.used + 1200000));
          stageMark('ida', markIda);
          if (x) {
            const total = simplifyMoves(x);
            if (total.length < solver.bestLen && verifySolution(solver.cubie, total)) {
              winCounts.idaUp++;
              adoptBest(solver, total);
            }
          }
        }
      } catch { /* keep the incumbent */ }
      if (solver.bestLen < before) { solver.tpDone = false; solver.segDone = false; }
    }
    if (budget.used === roundStart) break; // no stage could spend: done
  }
  // Worst-3 finisher sweep: if budget remains after every cube reports
  // done, spend it on a fresh segment polish (tried splits and shuffles
  // reset, so paths get a second full-slice chance) for the three
  // longest solutions, where a single move is worth the most points. A
  // second pass runs only when the first improved something.
  budget.limit = TOTAL_NODE_BUDGET;
  for (let pass = 0; pass < 2 && budget.used <= budget.limit; pass++) {
    const worst = [...solvers.values()]
      .filter((s) => s.bestLen >= 18)
      .sort((a, b) => b.bestLen - a.bestLen)
      .slice(0, 3);
    if (!worst.length) break;
    let improvedAny = false;
    for (const solver of worst) {
      if (budget.used > budget.limit) break;
      const before = solver.bestLen;
      try {
        solver.segDone = false;
        solver.segTried = new Set();
        solver.segTried2 = new Set();
        solver.shuffles = 0;
        const markSeg = budget.used;
        segmentPolish(solver, Math.min(budget.limit, budget.used + 800000));
        stageMark('seg', markSeg);
      } catch { /* keep the incumbent */ }
      if (solver.bestLen < before) improvedAny = true;
    }
    if (!improvedAny) break;
  }
  if (process.env.MAKEFUN_DEBUG) console.error('FINAL used', budget.used, [...solvers.entries()].map(([id, s]) => id + ':' + s.bestLen + '/lb' + fullLB2(s.cubie) + (s.tpDone ? '/tpD' : '') + (s.segDone ? '/segD' : '')).join(' '), 'STAGES', JSON.stringify(stageNodes), 'WINS', JSON.stringify(winCounts));
  writeOutputs();
}
main();
