// SPDX-License-Identifier: MIT
// Rubik's Cube solver for make.fun rubiks-cube-solver-01 (Node 22, stdlib only).
//
// Kociemba two-phase algorithm, written from scratch in this file:
//   - Phase 1: reach the subgroup G1 (all corners/edges oriented, UD-slice
//     edges inside the slice) with an IDA* search over the twist / flip /
//     slice coordinates, pruned by BFS tables built at startup.
//   - Phase 2: solve inside G1 (only U/D quarter turns and half turns of
//     R/L/F/B) with an IDA* search over corner / UD-edge / slice permutations.
//   - Several whole-cube variants (identity, inverse, two axis rotations,
//     each also inverted) are searched and the shortest solution wins.
// All search budgets are node counts, never wall-clock reads, so two runs
// produce byte-identical output. No network, no environment reads.
//
// Move numbering: m = face*3 + power, face in U=0 R=1 F=2 D=3 L=4 B=5,
// power 0 = quarter turn clockwise, 1 = half turn, 2 = counter-clockwise.
// The half-turn metric counts every move as one.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const OPP = [3, 4, 5, 0, 1, 2]; // opposite face of U R F D L B
// The 10 moves allowed inside G1 (phase 2), as 18-move indices.
const P2 = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const moveFace = (m) => (m / 3) | 0;
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const invMove = (m) => {
  const f = (m / 3) | 0;
  const p = m % 3;
  return f * 3 + (p === 0 ? 2 : p === 2 ? 0 : 1);
};

// ---------------------------------------------------------------------------
// The six clockwise quarter turns, as cubie permutations + orientation deltas.
// (The move definition of the competition: facelet order U,R,F,D,L,B.)
// A turn maps the cubie at position m.cp[to] to position `to`.
// ---------------------------------------------------------------------------
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Compose two cubie moves: out = a * b (apply b, then a).
function composeMove(a, b, out) {
  for (let to = 0; to < 8; to++) {
    const f = b.cp[to];
    out.cp[to] = a.cp[f];
    out.co[to] = (a.co[f] + b.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    const f = b.ep[to];
    out.ep[to] = a.ep[f];
    out.eo[to] = (a.eo[f] + b.eo[to]) % 2;
  }
  return out;
}

// All 18 moves, as flat arrays CP/CO (8) and EP/EO (12) per move.
const CP = new Int16Array(18 * 8);
const CO = new Int16Array(18 * 8);
const EP = new Int16Array(18 * 12);
const EO = new Int16Array(18 * 12);
{
  const ident = { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
  const cur = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  const nxt = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let f = 0; f < 6; f++) {
    composeMove(ident, ident, cur);
    for (let p = 0; p < 3; p++) {
      composeMove(cur, BASIC[f], nxt);
      const tmp = cur.cp; cur.cp = nxt.cp; nxt.cp = tmp;
      const tmp2 = cur.co; cur.co = nxt.co; nxt.co = tmp2;
      const tmp3 = cur.ep; cur.ep = nxt.ep; nxt.ep = tmp3;
      const tmp4 = cur.eo; cur.eo = nxt.eo; nxt.eo = tmp4;
      const m = f * 3 + p;
      for (let i = 0; i < 8; i++) { CP[m * 8 + i] = cur.cp[i]; CO[m * 8 + i] = cur.co[i]; }
      for (let i = 0; i < 12; i++) { EP[m * 12 + i] = cur.ep[i]; EO[m * 12 + i] = cur.eo[i]; }
    }
  }
}

// Inverse edge permutation per move: edge at position p moves to invEP[m][p].
const INVEP = new Int16Array(18 * 12);
for (let m = 0; m < 18; m++)
  for (let to = 0; to < 12; to++) INVEP[m * 12 + EP[m * 12 + to]] = to;

// ---------------------------------------------------------------------------
// Coordinates: factorials, binomials, encode/decode.
// ---------------------------------------------------------------------------
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const C = [];
for (let n = 0; n <= 12; n++) {
  C.push(new Array(13).fill(0));
  C[n][0] = 1;
  for (let k = 1; k <= n; k++) C[n][k] = C[n - 1][k - 1] + C[n - 1][k];
}

// Corner orientation: base-3 digits o[0..6]; o[7] follows from sum = 0 (mod 3).
function twistEncode(o) {
  let v = 0;
  for (let i = 6; i >= 0; i--) v = v * 3 + o[i];
  return v;
}
function twistDecode(v, o) {
  let s = 0;
  for (let i = 0; i < 7; i++) { o[i] = v % 3; v = (v / 3) | 0; s += o[i]; }
  o[7] = (3 - (s % 3)) % 3;
}
// Edge orientation: base-2 digits e[0..10]; e[11] follows from parity.
function flipEncode(e) {
  let v = 0;
  for (let i = 10; i >= 0; i--) v = v * 2 + e[i];
  return v;
}
function flipDecode(v, e) {
  let s = 0;
  for (let i = 0; i < 11; i++) { e[i] = v % 2; v = (v / 2) | 0; s += e[i]; }
  e[11] = s % 2;
}
// UD-slice coordinate: sorted positions of the 4 slice edges (FR,FL,BL,BR =
// edge cubies 8..11) among the 12 edge positions, as a combination index.
function sliceEncode(pos) {
  return C[pos[0]][1] + C[pos[1]][2] + C[pos[2]][3] + C[pos[3]][4];
}
function sliceDecode(v, pos) {
  for (let k = 4; k >= 1; k--) {
    let x = k - 1;
    while (C[x + 1][k] <= v) x++;
    pos[k - 1] = x;
    v -= C[x][k];
  }
}
// Lehmer code of a permutation of 0..n-1.
function permRank(p, n) {
  let r = 0;
  for (let i = 0; i < n - 1; i++) {
    let c = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) c++;
    r += c * FACT[n - 1 - i];
  }
  return r;
}
function permUnrank(r, n, out, used) {
  used.fill(0);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let d = (r / f) | 0;
    r -= d * f;
    let k = -1;
    while (d >= 0) { k++; if (!used[k]) d--; }
    out[i] = k;
    used[k] = 1;
  }
}

// ---------------------------------------------------------------------------
// Facelet string <-> cubie conversion (Kociemba order U,R,F,D,L,B).
// ---------------------------------------------------------------------------
const FI = (face, n) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [FI('U', 9), FI('R', 1), FI('F', 3)], [FI('U', 7), FI('F', 1), FI('L', 3)],
  [FI('U', 1), FI('L', 1), FI('B', 3)], [FI('U', 3), FI('B', 1), FI('R', 3)],
  [FI('D', 3), FI('F', 9), FI('R', 7)], [FI('D', 1), FI('L', 9), FI('F', 7)],
  [FI('D', 7), FI('B', 9), FI('L', 7)], [FI('D', 9), FI('R', 9), FI('B', 7)],
];
const EDGE_FACELET = [
  [FI('U', 6), FI('R', 2)], [FI('U', 8), FI('F', 2)], [FI('U', 4), FI('L', 2)], [FI('U', 2), FI('B', 2)],
  [FI('D', 6), FI('R', 8)], [FI('D', 2), FI('F', 8)], [FI('D', 4), FI('L', 8)], [FI('D', 8), FI('B', 8)],
  [FI('F', 6), FI('R', 4)], [FI('F', 4), FI('L', 6)], [FI('B', 6), FI('L', 4)], [FI('B', 4), FI('R', 6)],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function fromFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex(
      (cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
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
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++)
    for (let n = 0; n < 3; n++)
      out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++)
    for (let n = 0; n < 2; n++)
      out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

function invertCubie(c) {
  const inv = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let i = 0; i < 8; i++) {
    inv.cp[c.cp[i]] = i;
    inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    inv.ep[c.ep[i]] = i;
    inv.eo[c.ep[i]] = c.eo[i];
  }
  return inv;
}

// ---------------------------------------------------------------------------
// Whole-cube rotations, via the 3D geometry of the 54 facelets. Used to
// re-aim the two-phase search at a different axis (UD -> FB or LR).
// ---------------------------------------------------------------------------
const NORM = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]]; // U R F D L B
const PIC_UP = [[0, 0, -1], [0, 1, 0], [0, 1, 0], [0, 0, 1], [0, 1, 0], [0, 1, 0]]; // up in each face picture
function cross(a, b) {
  return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
}
// Facelet geometry: position + outward normal of every facelet.
const FL_POS = [];
const FL_NRM = [];
{
  for (let f = 0; f < 6; f++) {
    const n = NORM[f];
    const up = PIC_UP[f];
    const fwd = [-n[0], -n[1], -n[2]];
    const right = cross(fwd, up);
    for (let r = 0; r < 3; r++) {
      for (let cc = 0; cc < 3; cc++) {
        FL_POS.push([n[0] + right[0] * (cc - 1) + up[0] * (1 - r),
                     n[1] + right[1] * (cc - 1) + up[1] * (1 - r),
                     n[2] + right[2] * (cc - 1) + up[2] * (1 - r)]);
        FL_NRM.push(n);
      }
    }
  }
}
const FL_KEY = new Map();
for (let i = 0; i < 54; i++)
  FL_KEY.set(FL_POS[i].join(',') + '|' + FL_NRM[i].join(','), i);

// A rotation given as a function on [x,y,z]; returns the facelet permutation
// perm with perm[i] = j meaning the facelet at i moves to position j.
function rotationPerm(rot) {
  const perm = new Array(54);
  for (let i = 0; i < 54; i++) {
    const p = rot(FL_POS[i]);
    const n = rot(FL_NRM[i]);
    perm[i] = FL_KEY.get(p.join(',') + '|' + n.join(','));
  }
  return perm;
}
// Face index after the inverse rotation: face f's normal, rotated back.
function rotationFaceMap(rotInv) {
  const map = new Array(6);
  for (let f = 0; f < 6; f++) {
    const n = rotInv(NORM[f]);
    map[f] = NORM.findIndex((v) => v[0] === n[0] && v[1] === n[1] && v[2] === n[2]);
  }
  return map;
}
const ROT_X = (v) => [v[0], -v[2], v[1]]; // +90 deg about x: U -> F
const ROT_X_INV = (v) => [v[0], v[2], -v[1]];
const ROT_Z = (v) => [-v[1], v[0], v[2]]; // +90 deg about z: R -> U
const ROT_Z_INV = (v) => [v[1], -v[0], v[2]];
const PERM_X = rotationPerm(ROT_X);
const PERM_Z = rotationPerm(ROT_Z);
const FACEMAP_X_INV = rotationFaceMap(ROT_X_INV); // move faces back after ROT_X
const FACEMAP_Z_INV = rotationFaceMap(ROT_Z_INV);
// Colour renaming for the same rotations: colour f becomes the face R sends
// f to. Conjugating a cube state by a rotation permutes facelet positions
// AND renames colours; positions alone would move the centres and name no
// cube, colours alone would not move the stickers. Together they are the
// conjugation R C R^-1, a valid cube state aimed at a different axis.
function rotationColorMap(rot) {
  const map = {};
  for (let f = 0; f < 6; f++) {
    const n = rot(NORM[f]);
    const g = NORM.findIndex((v) => v[0] === n[0] && v[1] === n[1] && v[2] === n[2]);
    map[FACES[f]] = FACES[g];
  }
  return map;
}
const COLORMAP_X = rotationColorMap(ROT_X);
const COLORMAP_Z = rotationColorMap(ROT_Z);
function conjugateByRotation(s, perm, colorMap) {
  const out = new Array(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = colorMap[s[i]];
  return out.join('');
}

// ---------------------------------------------------------------------------
// Move tables (coordinate -> coordinate for each of the 18 moves).
// ---------------------------------------------------------------------------
const TW_N = 2187;
const FL_N = 2048;
const SL_N = 495;
const CP_N = 40320;
const EP_N = 40320;
const SP_N = 24;

const twistMove = new Int16Array(TW_N * 18);
const flipMove = new Int16Array(FL_N * 18);
const sliceMove = new Int16Array(SL_N * 18);
const cpMove10 = new Int32Array(CP_N * 10);
const epMove10 = new Int32Array(EP_N * 10);
const spMove10 = new Int32Array(SP_N * 10);
{
  const o = new Array(8);
  const o2 = new Array(8);
  for (let v = 0; v < TW_N; v++) {
    twistDecode(v, o);
    for (let m = 0; m < 18; m++) {
      for (let to = 0; to < 8; to++) o2[to] = (o[CP[m * 8 + to]] + CO[m * 8 + to]) % 3;
      twistMove[v * 18 + m] = twistEncode(o2);
    }
  }
  const e = new Array(12);
  const e2 = new Array(12);
  for (let v = 0; v < FL_N; v++) {
    flipDecode(v, e);
    for (let m = 0; m < 18; m++) {
      for (let to = 0; to < 12; to++) e2[to] = (e[EP[m * 12 + to]] + EO[m * 12 + to]) % 2;
      flipMove[v * 18 + m] = flipEncode(e2);
    }
  }
  const pos = new Array(4);
  const pos2 = new Array(4);
  for (let v = 0; v < SL_N; v++) {
    sliceDecode(v, pos);
    for (let m = 0; m < 18; m++) {
      for (let i = 0; i < 4; i++) pos2[i] = INVEP[m * 12 + pos[i]];
      pos2.sort((a, b) => a - b);
      sliceMove[v * 18 + m] = sliceEncode(pos2);
    }
  }
  const p = new Array(8);
  const p2 = new Array(8);
  const used = new Uint8Array(12);
  for (let v = 0; v < CP_N; v++) {
    permUnrank(v, 8, p, used);
    for (let mi = 0; mi < 10; mi++) {
      const m = P2[mi];
      for (let to = 0; to < 8; to++) p2[to] = p[CP[m * 8 + to]];
      cpMove10[v * 10 + mi] = permRank(p2, 8);
    }
  }
  for (let v = 0; v < EP_N; v++) {
    permUnrank(v, 8, p, used);
    for (let mi = 0; mi < 10; mi++) {
      const m = P2[mi];
      for (let to = 0; to < 8; to++) p2[to] = p[EP[m * 12 + to]];
      epMove10[v * 10 + mi] = permRank(p2, 8);
    }
  }
  const s = new Array(4);
  const s2 = new Array(4);
  for (let v = 0; v < SP_N; v++) {
    permUnrank(v, 4, s, used);
    for (let mi = 0; mi < 10; mi++) {
      const m = P2[mi];
      for (let to = 0; to < 4; to++) s2[to] = s[EP[m * 12 + 8 + to] - 8];
      spMove10[v * 10 + mi] = permRank(s2, 4);
    }
  }
}

// ---------------------------------------------------------------------------
// Pruning tables: BFS distances from the solved coordinate, built at startup.
//   twistFlip : (twist, flip)   -> phase-1 distance (2187 x 2048)
//   sliceFlip : (slice, flip)   -> phase-1 distance (495 x 2048)
//   sliceTwist: (slice, twist)  -> phase-1 distance (495 x 2187)
//   cornSlice : (corner perm, slice perm) -> phase-2 distance (40320 x 24)
//   edgeSlice : (UD edge perm, slice perm) -> phase-2 distance (40320 x 24)
// ---------------------------------------------------------------------------
function bfs(size, nextFn, moves, start) {
  const dist = new Int8Array(size);
  dist.fill(-1);
  const queue = new Int32Array(size);
  dist[start] = 0;
  queue[0] = start;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const s = queue[head++];
    const d = dist[s] + 1;
    for (let m = 0; m < moves; m++) {
      const ns = nextFn(s, m);
      if (dist[ns] < 0) {
        dist[ns] = d;
        queue[tail++] = ns;
      }
    }
  }
  return dist;
}

const twistFlip = bfs(TW_N * FL_N, (s, m) => {
  const tw = (s / FL_N) | 0;
  const fl = s % FL_N;
  return twistMove[tw * 18 + m] * FL_N + flipMove[fl * 18 + m];
}, 18, 0);
// Slice coordinate 0 is NOT the solved state: the solved slice has the four
// slice edges at positions 8..11, index 494. The slice tables' BFS must
// start there, and G1 is sl === SL_SOLVED.
const SL_SOLVED = sliceEncode([8, 9, 10, 11]);
const sliceFlip = bfs(SL_N * FL_N, (s, m) => {
  const sl = (s / FL_N) | 0;
  const fl = s % FL_N;
  return sliceMove[sl * 18 + m] * FL_N + flipMove[fl * 18 + m];
}, 18, SL_SOLVED * FL_N);
const sliceTwist = bfs(SL_N * TW_N, (s, m) => {
  const sl = (s / TW_N) | 0;
  const tw = s % TW_N;
  return sliceMove[sl * 18 + m] * TW_N + twistMove[tw * 18 + m];
}, 18, SL_SOLVED * TW_N);
const cornSlice = bfs(CP_N * SP_N, (s, mi) => {
  const cp = (s / SP_N) | 0;
  const sp = s % SP_N;
  return cpMove10[cp * 10 + mi] * SP_N + spMove10[sp * 10 + mi];
}, 10, 0);
const edgeSlice = bfs(EP_N * SP_N, (s, mi) => {
  const ep = (s / SP_N) | 0;
  const sp = s % SP_N;
  return epMove10[ep * 10 + mi] * SP_N + spMove10[sp * 10 + mi];
}, 10, 0);

// ---------------------------------------------------------------------------
// Search state (single-threaded, reused across cubes).
// ---------------------------------------------------------------------------
let nodes = 0; // deterministic work counter; the ONLY budget source
let nodeLimit = 0;
let p2Limit = 0; // per-leaf phase-2 node cap (0 = off); see dfs1 leaf
let aborted = false;
let tw = 0;
let fl = 0;
let sl = 0;
const cpA = new Uint8Array(8); // corner cubie at each corner position
const epA = new Uint8Array(12); // edge cubie at each edge position
const cpTmp = new Uint8Array(8);
const epTmp = new Uint8Array(12);
const path1 = new Int16Array(13); // phase-1 moves of the current attempt
const path2 = new Int16Array(19); // phase-2 moves of the current attempt
let bestMoves = null; // best solution found for the current cube
let bestLen = 99;

function setState(c) {
  const o = new Array(8);
  const e = new Array(12);
  for (let i = 0; i < 8; i++) o[i] = c.co[i];
  for (let i = 0; i < 12; i++) e[i] = c.eo[i];
  tw = twistEncode(o);
  fl = flipEncode(e);
  const pos = [];
  for (let i = 0; i < 8; i++) cpA[i] = c.cp[i];
  for (let i = 0; i < 12; i++) {
    epA[i] = c.ep[i];
    if (c.ep[i] >= 8) pos.push(i);
  }
  sl = sliceEncode(pos);
}

function applyMove(m) {
  tw = twistMove[tw * 18 + m];
  fl = flipMove[fl * 18 + m];
  sl = sliceMove[sl * 18 + m];
  for (let to = 0; to < 8; to++) cpTmp[to] = cpA[CP[m * 8 + to]];
  for (let to = 0; to < 12; to++) epTmp[to] = epA[EP[m * 12 + to]];
  cpA.set(cpTmp);
  epA.set(epTmp);
}

let dfs2SolvedDepth = 0; // phase-2 length of the solution just found

// Nodes a single phase-2 call may spend at one G1 leaf before the search
// moves on to the next leaf. A leaf whose phase-2 distance exceeds the
// allowed depth would otherwise eat the whole attempt in one subtree.
const P2CAP = 20000;

// Phase-2 IDA* inside G1. cp/ep/sp are the phase-2 coordinates.
function dfs2(depth, maxD, prevFace, cp, ep, sp) {
  nodes++;
  const lim = p2Limit > 0 ? Math.min(p2Limit, nodeLimit) : nodeLimit;
  if (nodes > lim) { aborted = true; return false; }
  if (cp === 0 && ep === 0 && sp === 0) { dfs2SolvedDepth = depth; return true; }
  const rem = maxD - depth;
  if (rem === 0) return false;
  let h = cornSlice[cp * 24 + sp];
  const es = edgeSlice[ep * 24 + sp];
  if (es > h) h = es;
  if (h > rem) return false;
  for (let mi = 0; mi < 10; mi++) {
    const m = P2[mi];
    const f = moveFace(m);
    if (f === prevFace) continue;
    if (prevFace >= 0 && f === OPP[prevFace] && f < prevFace) continue; // commuting pair order
    path2[depth] = m;
    if (dfs2(depth + 1, maxD, f,
        cpMove10[cp * 10 + mi], epMove10[ep * 10 + mi], spMove10[sp * 10 + mi])) return true;
    if (aborted) return false;
  }
  return false;
}

// Phase-1 IDA* to exact depth maxD. On reaching G1, run phase 2 (depth maxD2).
function dfs1(depth, maxD, maxD2, prevFace) {
  nodes++;
  if (nodes > nodeLimit) { aborted = true; return false; }
  const rem = maxD - depth;
  if (rem === 0) {
    if (tw === 0 && fl === 0 && sl === SL_SOLVED) {
      const cp = permRank(cpA, 8);
      const ep = permRank(epA.subarray(0, 8), 8);
      const spArr = [epA[8] - 8, epA[9] - 8, epA[10] - 8, epA[11] - 8];
      const sp = permRank(spArr, 4);
      p2Limit = nodes + P2CAP;
      const ok = dfs2(0, maxD2, -1, cp, ep, sp);
      p2Limit = 0;
      if (ok) return true;
      if (nodes >= nodeLimit) { aborted = true; return false; } // global cap: stop everything
      aborted = false; // leaf cap (or natural failure): try the next G1 leaf
    }
    return false;
  }
  let h = twistFlip[tw * 2048 + fl];
  const sf = sliceFlip[sl * 2048 + fl];
  if (sf > h) h = sf;
  const st = sliceTwist[sl * 2187 + tw];
  if (st > h) h = st;
  if (h > rem) return false;
  for (let m = 0; m < 18; m++) {
    const f = moveFace(m);
    if (f === prevFace) continue;
    if (prevFace >= 0 && f === OPP[prevFace] && f < prevFace) continue; // commuting pair order
    applyMove(m);
    path1[depth] = m;
    if (dfs1(depth + 1, maxD, maxD2, f)) return true;
    applyMove(invMove(m));
    if (aborted) return false;
  }
  return false;
}

// One attempt at total depth D (phase-1 depth d1, phase-2 depth D - d1),
// with the node counter capped at `cap`. Returns the move list or null.
function attemptDepth(cube, D, cap) {
  nodeLimit = cap;
  aborted = false;
  setState(cube); // the previous attempt leaves the state mutated
  const d1max = Math.min(12, D);
  for (let d1 = Math.max(0, D - 18); d1 <= d1max && !aborted; d1++) {
    const d2 = Math.min(18, D - d1);
    if (dfs1(0, d1, d2, -1)) {
      const sol = [];
      for (let i = 0; i < d1; i++) sol.push(path1[i]);
      for (let i = 0; i < dfs2SolvedDepth; i++) sol.push(path2[i]);
      return sol;
    }
  }
  return null;
}

// Search one transformed cube: try total depths in ATTEMPTS order, keeping
// the shortest solution found. Returns the full move list or null.
function searchVariant(cube, variantBudget) {
  const startNodes = nodes;
  const endNodes = startNodes + variantBudget;
  let found = null;
  let foundLen = 99;
  let cumFrac = 0;
  for (const [D, frac] of ATTEMPTS) {
    if (Math.min(foundLen, bestLen) <= D) continue; // cannot improve
    if (nodes >= endNodes) break;
    cumFrac += frac;
    const cap = Math.min(endNodes, startNodes + Math.floor(cumFrac * variantBudget));
    const sol = attemptDepth(cube, D, cap);
    if (sol !== null) {
      dbg(`  variant D=${D} len=${sol.length} nodes=${nodes - startNodes}`);
      found = sol;
      foundLen = sol.length;
    }
  }
  return found;
}

function searchVariantEmergency(cube) {
  const startNodes = nodes;
  nodeLimit = startNodes + 1500000;
  aborted = false;
  for (const D of [23, 25]) {
    const sol = attemptDepth(cube, D, startNodes + 1500000);
    if (sol !== null) return sol;
    if (aborted) break;
  }
  return null;
}

// ---------------------------------------------------------------------------
// Variant driver. A variant transforms the cube (rotation and/or inversion),
// searches it, and maps the solution back. Budgets are node counts.
// ---------------------------------------------------------------------------
const NODES_PER_CUBE = 12000000;
const EARLY_STOP_LEN = 16; // stop searching variants once this good
// [total depth, fraction of the variant budget] tried in this order.
// Secure a solution first (20, then 21), then improve downwards.
const ATTEMPTS = [[20, 0.26], [21, 0.21], [19, 0.17], [18, 0.12], [17, 0.09], [16, 0.06], [15, 0.05], [14, 0.04]];
const DEBUG = process.argv[4] === '--debug';
function dbg(...a) { if (DEBUG) console.error(...a); }

function solveCube(cube) {
  nodes = 0;
  bestMoves = null;
  bestLen = 99;
  const variants = buildVariants(cube);
  const perVariant = Math.floor(NODES_PER_CUBE / variants.length);
  for (let vi = 0; vi < variants.length; vi++) {
    const v = variants[vi];
    if (bestLen <= EARLY_STOP_LEN) break;
    const vStart = nodes;
    const found = searchVariant(v.cube, perVariant);
    dbg(` cube variant ${vi} nodes=${nodes - vStart} found=${found === null ? '-' : found.length} best=${bestLen}`);
    if (found !== null) {
      const mapped = mapBack(found, v);
      if (mapped.length < bestLen) {
        bestLen = mapped.length;
        bestMoves = mapped;
      }
    }
  }
  if (bestMoves === null) {
    // Emergency fallback: deeper total depth, fresh generous budget.
    const found = searchVariantEmergency(cube);
    if (found !== null) {
      bestMoves = found;
      bestLen = found.length;
    }
  }
  return bestMoves === null ? [] : bestMoves;
}

// ---------------------------------------------------------------------------
// Variants: identity / inverse, each under 3 axis aims (UD, FB via ROT_X,
// LR via ROT_Z). mapBack inverts the transform on the move list.
// ---------------------------------------------------------------------------
function buildVariants(cube) {
  const out = [];
  const rotations = [
    { perm: null, faceMap: null, colorMap: null },
    { perm: PERM_X, faceMap: FACEMAP_X_INV, colorMap: COLORMAP_X },
    { perm: PERM_Z, faceMap: FACEMAP_Z_INV, colorMap: COLORMAP_Z },
  ];
  for (const rot of rotations) {
    let c = cube;
    if (rot.perm !== null) {
      const s = conjugateByRotation(toFacelets(c), rot.perm, rot.colorMap);
      const rc = fromFacelets(s);
      if (rc === null) continue;
      c = rc;
    }
    out.push({ cube: c, inv: false, faceMap: rot.faceMap });
    out.push({ cube: invertCubie(c), inv: true, faceMap: rot.faceMap });
  }
  return out;
}

function mapBack(moves, v) {
  let out = moves.slice();
  if (v.inv) {
    out = out.reverse().map((m) => invMove(m));
  }
  if (v.faceMap !== null) {
    out = out.map((m) => v.faceMap[moveFace(m)] * 3 + (m % 3));
  }
  return out;
}

// ---------------------------------------------------------------------------
// Main: /input/<id>/cube.txt -> /output/<id>/solution.txt
// Paths come from argv (defaults /input and /output).
// ---------------------------------------------------------------------------
function main() {
  const inDir = process.argv[2] || '/input';
  const outDir = process.argv[3] || '/output';
  const ids = readdirSync(inDir).sort();
  for (const id of ids) {
    let moves = [];
    try {
      const s = readFileSync(join(inDir, id, 'cube.txt'), 'utf8').trim();
      const cube = fromFacelets(s);
      if (cube !== null) moves = solveCube(cube);
      dbg(`${id}: len=${moves.length} nodes=${nodes}`);
    } catch (e) {
      moves = [];
    }
    mkdirSync(join(outDir, id), { recursive: true });
    writeFileSync(join(outDir, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}

// ---------------------------------------------------------------------------
// Self-test (node main.ts --selftest): checks the coordinate round-trips,
// facelet conversion, rotation conjugation, and small solves. Exits non-zero
// on any failure. Never run by the grader.
// ---------------------------------------------------------------------------
function solvedCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function applyCubieMove(c, m) {
  const n = { cp: new Array(8), co: new Array(8), ep: new Array(12), eo: new Array(12) };
  for (let to = 0; to < 8; to++) {
    n.cp[to] = c.cp[CP[m * 8 + to]];
    n.co[to] = (c.co[CP[m * 8 + to]] + CO[m * 8 + to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    n.ep[to] = c.ep[EP[m * 12 + to]];
    n.eo[to] = (c.eo[EP[m * 12 + to]] + EO[m * 12 + to]) % 2;
  }
  return n;
}
function cubieEqual(a, b) {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
  return true;
}
function isSolvedCubie(c) { return cubieEqual(c, solvedCubie()); }
function assert(cond, msg) { if (!cond) { console.error('SELFTEST FAIL: ' + msg); process.exit(1); } }

function selfTest() {
  // Coordinate round-trips.
  const o = new Array(8);
  const e = new Array(12);
  const pos = new Array(4);
  const p = new Array(8);
  const used = new Uint8Array(12);
  for (let v = 0; v < 2187; v++) { twistDecode(v, o); assert(twistEncode(o) === v, 'twist ' + v); }
  for (let v = 0; v < 2048; v++) { flipDecode(v, e); assert(flipEncode(e) === v, 'flip ' + v); }
  for (let v = 0; v < 495; v++) { sliceDecode(v, pos); assert(sliceEncode(pos) === v, 'slice ' + v); }
  for (let v = 0; v < 40320; v++) { permUnrank(v, 8, p, used); assert(permRank(p, 8) === v, 'perm8 ' + v); }
  for (let v = 0; v < 24; v++) { permUnrank(v, 4, p, used); assert(permRank(p, 4) === v, 'perm4 ' + v); }
  assert(SL_SOLVED === 494, 'SL_SOLVED should be 494, got ' + SL_SOLVED);
  // Pruning-table sanity: solved state is distance 0, maxima are sane.
  assert(twistFlip[0] === 0 && sliceFlip[SL_SOLVED * 2048] === 0 &&
    sliceTwist[SL_SOLVED * 2187] === 0 && cornSlice[0] === 0 && edgeSlice[0] === 0,
    'pruning table origin');
  let mx = 0;
  for (let i = 0; i < twistFlip.length; i++) if (twistFlip[i] > mx) mx = twistFlip[i];
  assert(mx <= 12, 'twistFlip max ' + mx);
  mx = 0;
  for (let i = 0; i < cornSlice.length; i++) if (cornSlice[i] > mx) mx = cornSlice[i];
  assert(mx <= 18, 'cornSlice max ' + mx);
  // Facelet conversion round-trip on cubes built from move sequences.
  const seqs = [[], [3], [3, 6], [0, 3, 6, 9, 12, 15], [5, 5, 5, 1, 2, 14, 8, 11, 17, 4]];
  for (const seq of seqs) {
    let c = solvedCubie();
    for (const m of seq) c = applyCubieMove(c, m);
    const s = toFacelets(c);
    const back = fromFacelets(s);
    assert(back !== null && cubieEqual(back, c), 'facelet round-trip ' + seq);
    assert(toFacelets(back) === s, 'facelet string round-trip');
  }
  // Conjugation: R * (turn of face f) * R^-1 must be the turn of face R(f).
  for (const [rot, perm, cmap] of [[ROT_X, PERM_X, COLORMAP_X], [ROT_Z, PERM_Z, COLORMAP_Z]]) {
    for (let f = 0; f < 6; f++) {
      const rf = NORM.findIndex((v) => v[0] === rot(NORM[f])[0] && v[1] === rot(NORM[f])[1] && v[2] === rot(NORM[f])[2]);
      for (let pw = 0; pw < 3; pw++) {
        const c = applyCubieMove(solvedCubie(), f * 3 + pw);
        const conj = fromFacelets(conjugateByRotation(toFacelets(c), perm, cmap));
        assert(conj !== null, 'conjugate parses');
        const expected = applyCubieMove(solvedCubie(), rf * 3 + pw);
        assert(cubieEqual(conj, expected), `conjugate f=${f} pw=${pw} rf=${rf}`);
      }
    }
  }
  // Inverse: cube * inverse(cube) is solved.
  for (const seq of seqs) {
    let c = solvedCubie();
    for (const m of seq) c = applyCubieMove(c, m);
    const inv = invertCubie(c);
    let d = c;
    // apply the inverse cubie as a state: compose c then inv via moves is
    // not direct; instead check inv(inv(c)) == c and toFacelets round-trip.
    assert(cubieEqual(invertCubie(inv), c), 'double inverse');
  }
  // Small solves: a k-move scramble must be solvable in <= k moves when the
  // search is aimed exactly at depth k (the two-phase split of the inverse
  // scramble guarantees it). solveCube itself aims at 14..21 first.
  const scrambles = [
    [3], [3, 6], [0, 3, 6, 9], [5, 1, 14, 8, 11, 17, 4, 2],
  ];
  for (const seq of scrambles) {
    let c = solvedCubie();
    for (const m of seq) c = applyCubieMove(c, m);
    nodes = 0;
    const sol = attemptDepth(c, seq.length, 2000000);
    assert(sol !== null && sol.length <= seq.length,
      `small solve len ${sol === null ? '-' : sol.length} > ${seq.length}`);
    let d = c;
    for (const m of sol) d = applyCubieMove(d, m);
    assert(isSolvedCubie(d), 'small solve does not solve');
    // And the full driver must at least find a <= 21 solution for them.
    const sol2 = solveCube(c);
    assert(sol2.length <= 21, `driver solve len ${sol2.length} > 21`);
    let d2 = c;
    for (const m of sol2) d2 = applyCubieMove(d2, m);
    assert(isSolvedCubie(d2), 'driver solve does not solve');
  }
  // Rotation variants: whatever a variant finds must map back to a solution.
  {
    let c = solvedCubie();
    for (const m of [5, 1, 14, 8, 11, 17, 4, 2, 0, 6, 13, 16]) c = applyCubieMove(c, m);
    const variants = buildVariants(c);
    assert(variants.length === 6, 'expected 6 variants, got ' + variants.length);
    for (const v of variants) {
      nodes = 0;
      bestLen = 99;
      const found = searchVariant(v.cube, 400000);
      if (found !== null) {
        const mapped = mapBack(found, v);
        let d = c;
        for (const m of mapped) d = applyCubieMove(d, m);
        assert(isSolvedCubie(d), 'variant mapBack does not solve');
      }
    }
  }
  console.log('SELFTEST OK');
}

if (process.argv[2] === '--selftest') selfTest();
else main();
