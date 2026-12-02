// Nonogram solver: line-solving propagation to a fixed point, probing
// (trial and error on the most constrained line's cells), then depth-first
// search branching on the line with the fewest consistent placements.
// Written from scratch for this competition.
//
// Determinism: the search is budgeted purely by work (node and probe
// counts), never by the wall clock, the environment, or anything outside
// /input and /bot, so two executions write byte-identical outputs.
//
// Usage: node main.ts  (reads /input/<id>/puzzle.txt, writes
// /output/<id>/solution.txt; MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR
// override the directories, as the kit's starter does.)

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Work budgets: counts of work, not time, so the run is deterministic.
// Calibrated on the practice set: the small puzzles solve in a few nodes;
// the large ones are out of reach of this search, so their budgets only
// buy a brief shot at an easier draw while keeping the whole set fast.
const MAX_NODES_TOTAL = 8000;
const MAX_NODES_PER_PUZZLE = 2000;
const MAX_PROBES_PER_PUZZLE = 2000;
// A line with more placements than this is never branched on: its true
// count may be astronomically larger than the capped count, and
// enumerating its placements would not finish. countPlacements reports
// cap + 1 for anything above the cap, so a capped count still selects a
// line (ties keep the first) but never passes this guard.
const PLACEMENT_CAP = 4096;

let nodesUsed = 0;
let probeTrials = 0;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (s: string | undefined): number[] => {
    const t = (s ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let r = 0; r < height; r++) rows.push(clue(lines[1 + r]));
  for (let c = 0; c < width; c++) cols.push(clue(lines[1 + height + c]));
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Line solving.
//
// known[i] is UNKNOWN / EMPTY / FILLED for the line's cells.
// Returns: null when the line is contradictory, otherwise a list of
// [index, value] forced cells (cells whose value is the same in every
// placement consistent with `known`).
//
// Forward DP over block ends, backward DP over block starts:
// F[b][p]     : block b-1 ends exactly at cell p (exclusive), the first b
//               blocks placed inside [0, p), every cell consistent.
// pre[b][s]   : first b blocks placed inside [0, s); the last block may
//               end exactly at s.
// preEnd[b][s]: first b blocks placed with the last ending at e <= s - 1
//               and the gap [e, s) clear -- the state a following block
//               may start from (enforces the mandatory 1-cell gap).
// suf[b][p]   : blocks b..k-1 placeable inside [p, n) with every gap cell
//               clear. A PURE suffix: it assumes nothing about the prefix,
//               so prefix and suffix compose soundly.
// start[b][s] : block b starts exactly at s in some full placement.
// A cell is possibly filled iff some start[b][s] covers it; possibly empty
// iff pre[b][j] and suf[b][j + 1] hold for some b (cell j is a gap).
// Every block's trailing gap cell is checked exactly once: by start[],
// by suf[]'s place branch, or by the explicit known[j] test -- a cell
// skipped by all three would let invalid placements through.
// ---------------------------------------------------------------------------
function lineSolve(n: number, clues: number[], known: Int8Array): [number, number][] | null {
  const k = clues.length;
  // Prefix counts of known FILLED / known EMPTY, for O(1) range checks.
  const fillPref = new Int32Array(n + 1);
  const empPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    fillPref[i + 1] = fillPref[i] + (known[i] === FILLED ? 1 : 0);
    empPref[i + 1] = empPref[i] + (known[i] === EMPTY ? 1 : 0);
  }
  const blockOk = (b: number, s: number): boolean =>
    empPref[s + clues[b]!] - empPref[s] === 0;

  const W = n + 1;
  const W2 = n + 2;
  const F = new Uint8Array((k + 1) * W);
  const pre = new Uint8Array((k + 1) * W);
  const preEnd = new Uint8Array((k + 1) * W);
  F[0] = 1;
  // pre[0][s] = preEnd[0][s] = no filled cell in [0, s).
  pre[0] = 1;
  preEnd[0] = 1;
  for (let s = 1; s <= n; s++) {
    const clear = known[s - 1] !== FILLED;
    pre[s] = clear && pre[s - 1] ? 1 : 0;
    preEnd[s] = clear && (preEnd[s - 1] || F[s - 1]) ? 1 : 0;
  }
  for (let b = 1; b <= k; b++) {
    const c = clues[b - 1]!;
    const fRow = b * W;
    const pRow = b * W;
    const pePrev = (b - 1) * W;
    for (let p = c; p <= n; p++) {
      const s = p - c;
      if (blockOk(b - 1, s) && preEnd[pePrev + s]) F[fRow + p] = 1;
    }
    // preEnd[b][s] = (preEnd[b][s-1] || F[b][s-1]) && cell s-1 is a gap.
    // pre[b][s] = preEnd[b][s] || F[b][s] (last block ends exactly at s).
    preEnd[pRow] = 0;
    pre[pRow] = F[fRow] ? 1 : 0;
    for (let s = 1; s <= n; s++) {
      const gapOk = known[s - 1] !== FILLED;
      preEnd[pRow + s] = gapOk && (preEnd[pRow + s - 1] || F[fRow + s - 1]) ? 1 : 0;
      pre[pRow + s] = (preEnd[pRow + s] || F[fRow + s]) ? 1 : 0;
    }
  }
  if (!pre[k * W + n]) return null;

  // Pure suffix DP. Width n+2 so p + c + 1 may be n + 1 (past the end).
  const suf = new Uint8Array((k + 1) * W2);
  const sRowK = k * W2;
  suf[sRowK + n] = 1;
  suf[sRowK + n + 1] = 1;
  for (let p = n - 1; p >= 0; p--) suf[sRowK + p] = known[p] !== FILLED && suf[sRowK + p + 1] ? 1 : 0;
  for (let b = k - 1; b >= 0; b--) {
    const c = clues[b]!;
    const sRow = b * W2;
    const sNext = (b + 1) * W2;
    // suf[b][n] = suf[b][n+1] = 0: no room left for block b.
    for (let p = n - 1; p >= 0; p--) {
      // Placing block b at p also needs its trailing gap cell p + c clear
      // (unless the block ends the line); the suffix past it starts at
      // p + c + 1 and would never check that cell.
      const place = p + c <= n && blockOk(b, p) && (p + c === n || known[p + c] !== FILLED) && suf[sNext + p + c + 1] ? 1 : 0;
      const gap = known[p] !== FILLED && suf[sRow + p + 1] ? 1 : 0;
      suf[sRow + p] = (place || gap) ? 1 : 0;
    }
  }
  // start[b][s]: block b starts exactly at s in some full placement.
  const start = new Uint8Array(k * W);
  for (let b = 0; b < k; b++) {
    const c = clues[b]!;
    const sRow = b * W;
    for (let s = 0; s + c <= n; s++) {
      if (!blockOk(b, s) || !preEnd[b * W + s]) continue;
      if (s + c === n) {
        if (b === k - 1) start[sRow + s] = 1;
      } else if (known[s + c] !== FILLED && suf[(b + 1) * W2 + s + c + 1]) {
        start[sRow + s] = 1;
      }
    }
  }

  // Possibly-filled via a difference array over start[].
  const diff = new Int32Array(n + 1);
  for (let b = 0; b < k; b++) {
    const c = clues[b]!;
    const sRow = b * W;
    for (let s = 0; s + c <= n; s++) {
      if (start[sRow + s]) { diff[s]++; diff[s + c]--; }
    }
  }
  const forced: [number, number][] = [];
  let run = 0;
  for (let j = 0; j < n; j++) {
    run += diff[j]!;
    const possFill = run > 0;
    // Possibly empty: some b with pre[b][j] and suf[b][j+1], cell not filled.
    let possEmpty = false;
    if (known[j] !== FILLED) {
      for (let b = 0; b <= k; b++) {
        if (pre[b * W + j] && suf[b * W2 + j + 1]) { possEmpty = true; break; }
      }
    }
    if (!possFill && !possEmpty) return null;
    if (known[j] === UNKNOWN) {
      if (possFill && !possEmpty) forced.push([j, FILLED]);
      else if (!possFill && possEmpty) forced.push([j, EMPTY]);
    }
  }
  return forced;
}

// Count consistent placements of a line, capped at cap + 1 (so a return of
// cap + 1 means "more than cap"). Same DP shape as lineSolve, counting.
function countPlacements(n: number, clues: number[], known: Int8Array, cap: number): number {
  const k = clues.length;
  const fillPref = new Int32Array(n + 1);
  const empPref = new Int32Array(n + 1);
  for (let i = 0; i < n; i++) {
    fillPref[i + 1] = fillPref[i] + (known[i] === FILLED ? 1 : 0);
    empPref[i + 1] = empPref[i] + (known[i] === EMPTY ? 1 : 0);
  }
  const W = n + 1;
  // cnt[b][p]: placements of first b blocks with block b-1 ending exactly at p.
  // S[b][s]: sum over e <= s-1 of cnt[b][e] with the gap [e, s) clear.
  const cnt = new Float64Array((k + 1) * W);
  const S = new Float64Array((k + 1) * W);
  cnt[0] = 1;
  S[0] = 1;
  for (let s = 1; s <= n; s++) S[s] = known[s - 1] !== FILLED ? S[s - 1]! : 0;
  for (let b = 1; b <= k; b++) {
    const c = clues[b - 1]!;
    const cRow = b * W;
    const sPrev = (b - 1) * W;
    for (let p = c; p <= n; p++) {
      const s = p - c;
      if (empPref[s + c] - empPref[s] === 0) {
        const v = S[sPrev + s]!;
        cnt[cRow + p] = v > cap ? cap + 1 : v;
      }
    }
    S[cRow] = 0;
    for (let s = 1; s <= n; s++) {
      if (known[s - 1] === FILLED) { S[cRow + s] = 0; continue; }
      let v = S[cRow + s - 1]! + cnt[cRow + s - 1]!;
      S[cRow + s] = v > cap ? cap + 1 : v;
    }
  }
  // Total placements: last block ends at e <= n with a clear gap after it,
  // including e == n (block ends exactly at the line's end).
  const total = S[k * W + n]! + cnt[k * W + n]!;
  return total > cap ? cap + 1 : total;
}

// Enumerate every placement of a line consistent with `known`, as a list of
// line assignments (Int8Array of length n). Caller guarantees the count is
// modest (it branches only on the line with the fewest placements).
function enumPlacements(
  n: number, clues: number[], known: Int8Array, out: Int8Array[],
): void {
  const k = clues.length;
  const cur = new Int8Array(n).fill(EMPTY);
  const rec = (b: number, pos: number): void => {
    if (b === k) {
      // Trailing gap must hold no known FILLED.
      for (let i = pos; i < n; i++) if (known[i] === FILLED) return;
      out.push(cur.slice());
      return;
    }
    const c = clues[b]!;
    // Latest start: leave room for the remaining blocks plus gaps.
    let rem = 0;
    for (let j = b + 1; j < k; j++) rem += clues[j]! + 1;
    const last = n - c - rem;
    for (let s = pos; s <= last; s++) {
      // Gap [pos, s) must hold no known FILLED.
      let ok = true;
      for (let i = pos; i < s; i++) if (known[i] === FILLED) { ok = false; break; }
      if (!ok) break; // a filled cell further right only makes it worse
      for (let i = s; i < s + c; i++) if (known[i] === EMPTY) { ok = false; break; }
      if (!ok) continue;
      // The mandatory gap cell right after this block must not be filled
      // (unless the block ends the line); the next block's gap scan starts
      // past it, so nothing else would ever check it.
      if (s + c < n && known[s + c] === FILLED) continue;
      for (let i = s; i < s + c; i++) cur[i] = FILLED;
      rec(b + 1, s + c + 1);
      for (let i = s; i < s + c; i++) cur[i] = EMPTY;
    }
  };
  rec(0, 0);
}

// ---------------------------------------------------------------------------
// Whole-grid solver.
// ---------------------------------------------------------------------------
class Solver {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
  grid: Int8Array; // UNKNOWN / EMPTY / FILLED, row-major
  nodeBudget: number;
  probeBudget: number;
  private rowDirty: Uint8Array;
  private colDirty: Uint8Array;
  private rowBuf: Int8Array;
  private colBuf: Int8Array;

  constructor(p: Puzzle, nodeBudget: number, probeBudget: number) {
    this.width = p.width;
    this.height = p.height;
    this.rows = p.rows;
    this.cols = p.cols;
    this.grid = new Int8Array(p.width * p.height).fill(UNKNOWN);
    this.nodeBudget = nodeBudget;
    this.probeBudget = probeBudget;
    this.rowDirty = new Uint8Array(p.height);
    this.colDirty = new Uint8Array(p.width);
    this.rowBuf = new Int8Array(p.width);
    this.colBuf = new Int8Array(p.height);
  }

  private rowLine(r: number, buf: Int8Array): void {
    const off = r * this.width;
    for (let c = 0; c < this.width; c++) buf[c] = this.grid[off + c]!;
  }

  private colLine(c: number, buf: Int8Array): void {
    for (let r = 0; r < this.height; r++) buf[r] = this.grid[r * this.width + c]!;
  }

  // Propagate line solving to a fixed point. Mutates this.grid.
  // Returns false on contradiction. When dirtyRow/dirtyCol are given,
  // only those lines start dirty (used for cheap probing trials); the
  // fixpoint still covers every line the changes touch.
  private propagate(dirtyRow = -1, dirtyCol = -1): boolean {
    const rowDirty = this.rowDirty;
    const colDirty = this.colDirty;
    rowDirty.fill(0);
    colDirty.fill(0);
    if (dirtyRow < 0) rowDirty.fill(1); else rowDirty[dirtyRow] = 1;
    if (dirtyCol < 0) colDirty.fill(1); else colDirty[dirtyCol] = 1;
    const rowBuf = this.rowBuf;
    const colBuf = this.colBuf;
    let anyDirty = true;
    while (anyDirty) {
      anyDirty = false;
      for (let r = 0; r < this.height; r++) {
        if (!rowDirty[r]) continue;
        rowDirty[r] = 0;
        this.rowLine(r, rowBuf);
        const forced = lineSolve(this.width, this.rows[r]!, rowBuf);
        if (forced === null) return false;
        for (const [c, v] of forced) {
          const idx = r * this.width + c;
          if (this.grid[idx] === UNKNOWN) {
            this.grid[idx] = v;
            colDirty[c] = 1;
            anyDirty = true;
          }
        }
      }
      for (let c = 0; c < this.width; c++) {
        if (!colDirty[c]) continue;
        colDirty[c] = 0;
        this.colLine(c, colBuf);
        const forced = lineSolve(this.height, this.cols[c]!, colBuf);
        if (forced === null) return false;
        for (const [r, v] of forced) {
          const idx = r * this.width + c;
          if (this.grid[idx] === UNKNOWN) {
            this.grid[idx] = v;
            rowDirty[r] = 1;
            anyDirty = true;
          }
        }
      }
    }
    return true;
  }

  // Trial: does setting cell (r, c) to v survive propagation? Restores
  // the grid either way; returns false on contradiction.
  private trySet(r: number, c: number, v: number): boolean {
    const saved = this.grid.slice();
    this.grid[r * this.width + c] = v;
    const ok = this.propagate(r, c);
    this.grid.set(saved);
    return ok;
  }

  // One probing round on the most constrained line: for each of its
  // unknown cells, try both values; a value that contradicts forces the
  // other. Returns 'dead' when some cell admits neither value.
  private probeRound(): 'dead' | 'progress' | 'none' {
    const rowBuf = this.rowBuf;
    const colBuf = this.colBuf;
    let bestCount = PLACEMENT_CAP + 1;
    let bestIsRow = true;
    let bestIdx = -1;
    for (let r = 0; r < this.height; r++) {
      this.rowLine(r, rowBuf);
      let unk = 0;
      for (let c = 0; c < this.width; c++) if (rowBuf[c] === UNKNOWN) unk++;
      if (unk === 0) continue;
      const cnt = countPlacements(this.width, this.rows[r]!, rowBuf, bestCount - 1);
      if (cnt <= bestCount) { bestCount = cnt; bestIsRow = true; bestIdx = r; if (cnt <= 2) break; }
    }
    if (bestCount > 2) {
      for (let c = 0; c < this.width; c++) {
        this.colLine(c, colBuf);
        let unk = 0;
        for (let r = 0; r < this.height; r++) if (colBuf[r] === UNKNOWN) unk++;
        if (unk === 0) continue;
        const cnt = countPlacements(this.height, this.cols[c]!, colBuf, bestCount - 1);
        if (cnt <= bestCount) { bestCount = cnt; bestIsRow = false; bestIdx = c; if (cnt <= 2) break; }
      }
    }
    if (bestIdx < 0) return 'none';
    const cells: [number, number][] = [];
    if (bestIsRow) {
      this.rowLine(bestIdx, rowBuf);
      for (let c = 0; c < this.width; c++) if (rowBuf[c] === UNKNOWN) cells.push([bestIdx, c]);
    } else {
      this.colLine(bestIdx, colBuf);
      for (let r = 0; r < this.height; r++) if (colBuf[r] === UNKNOWN) cells.push([r, bestIdx]);
    }
    const forced = new Map<number, number>();
    for (const [r, c] of cells) {
      if (this.probeBudget <= 0) break;
      const idx = r * this.width + c;
      if (forced.has(idx)) continue;
      this.probeBudget--;
      probeTrials++;
      const fillOk = this.trySet(r, c, FILLED);
      let emptyOk = true;
      if (fillOk) {
        if (this.probeBudget <= 0) break;
        this.probeBudget--;
        probeTrials++;
        emptyOk = this.trySet(r, c, EMPTY);
      }
      if (!fillOk && !emptyOk) return 'dead';
      if (!fillOk) forced.set(idx, EMPTY);
      else if (!emptyOk) forced.set(idx, FILLED);
    }
    if (forced.size === 0) return 'none';
    for (const [idx, v] of forced) this.grid[idx] = v;
    return this.propagate() ? 'progress' : 'dead';
  }

  private unknownCount(): number {
    let n = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === UNKNOWN) n++;
    return n;
  }

  // Depth-first search. Returns true when this.grid holds a full solution.
  search(depth = 0): boolean {
    if (nodesUsed >= MAX_NODES_TOTAL) return false;
    if (this.nodeBudget <= 0) return false;
    nodesUsed++;
    this.nodeBudget--;
    if (!this.propagate()) return false;
    if (this.unknownCount() === 0) return true;

    // Probe the most constrained line's cells (trial and error): each
    // contradiction forces a cell, which often collapses the search.
    const rounds = depth === 0 ? 3 : 1;
    for (let round = 0; round < rounds; round++) {
      const res = this.probeRound();
      if (res === 'dead') return false;
      if (res === 'none') break;
      if (this.unknownCount() === 0) return true;
    }

    // Choose the line with the fewest consistent placements (>= 2).
    const rowBuf = new Int8Array(this.width);
    const colBuf = new Int8Array(this.height);
    let bestCount = PLACEMENT_CAP + 1;
    let bestIsRow = true;
    let bestIdx = -1;
    for (let r = 0; r < this.height; r++) {
      this.rowLine(r, rowBuf);
      let unk = 0;
      for (let c = 0; c < this.width; c++) if (rowBuf[c] === UNKNOWN) unk++;
      if (unk === 0) continue;
      const cnt = countPlacements(this.width, this.rows[r]!, rowBuf, bestCount - 1);
      if (cnt <= bestCount) {
        bestCount = cnt; bestIsRow = true; bestIdx = r;
        if (cnt <= 2) break;
      }
    }
    if (bestCount > 2) {
      for (let c = 0; c < this.width; c++) {
        this.colLine(c, colBuf);
        let unk = 0;
        for (let r = 0; r < this.height; r++) if (colBuf[r] === UNKNOWN) unk++;
        if (unk === 0) continue;
        const cnt = countPlacements(this.height, this.cols[c]!, colBuf, bestCount - 1);
        if (cnt <= bestCount) {
          bestCount = cnt; bestIsRow = false; bestIdx = c;
          if (cnt <= 2) break;
        }
      }
    }
    // No branchable line, or the cheapest line has more placements than
    // the cap (its true count may be astronomically larger): give up.
    if (bestIdx < 0 || bestCount < 2 || bestCount > PLACEMENT_CAP) return false;

    // Enumerate the chosen line's placements and try each in turn.
    const saved = this.grid.slice();
    let placements: Int8Array[];
    if (bestIsRow) {
      this.rowLine(bestIdx, rowBuf);
      placements = [];
      enumPlacements(this.width, this.rows[bestIdx]!, rowBuf, placements);
    } else {
      this.colLine(bestIdx, colBuf);
      placements = [];
      enumPlacements(this.height, this.cols[bestIdx]!, colBuf, placements);
    }
    for (const pl of placements) {
      this.grid.set(saved);
      if (bestIsRow) {
        const off = bestIdx * this.width;
        for (let c = 0; c < this.width; c++) this.grid[off + c] = pl[c]!;
      } else {
        for (let r = 0; r < this.height; r++) this.grid[r * this.width + bestIdx] = pl[r]!;
      }
      if (this.search(depth + 1)) return true;
      if (nodesUsed >= MAX_NODES_TOTAL || this.nodeBudget <= 0) {
        this.grid.set(saved);
        return false;
      }
    }
    this.grid.set(saved);
    return false;
  }
}

function solvePuzzle(p: Puzzle): { grid: Int8Array; solved: boolean } {
  const budget = Math.min(MAX_NODES_PER_PUZZLE, MAX_NODES_TOTAL - nodesUsed);
  const solver = new Solver(p, Math.max(0, budget), MAX_PROBES_PER_PUZZLE);
  const solved = solver.search();
  return { grid: solver.grid, solved };
}

function main(): void {
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  for (const id of ids) {
    let puzzle: Puzzle | null = null;
    try {
      puzzle = parsePuzzle(readFileSync(join(inputDir, id, 'puzzle.txt'), 'utf8'));
    } catch {
      puzzle = null;
    }
    let out: string;
    if (puzzle === null) {
      out = '';
    } else {
      const { grid, solved } = solvePuzzle(puzzle);
      void solved;
      const lines: string[] = [];
      for (let r = 0; r < puzzle.height; r++) {
        let s = '';
        for (let c = 0; c < puzzle.width; c++) {
          s += grid[r * puzzle.width + c] === FILLED ? '#' : '.';
        }
        lines.push(s);
      }
      out = lines.join('\n') + '\n';
    }
    mkdirSync(join(outputDir, id), { recursive: true });
    writeFileSync(join(outputDir, id, 'solution.txt'), out);
  }
}

main();
