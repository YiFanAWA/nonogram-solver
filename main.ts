// Nonogram solver for make.fun's nonogram-solver-01-run-20261202.
// Written from scratch in this session.
//
// Approach:
//  * Exact line solving by forward/backward dynamic programming over the
//    block clues: for every cell of a line we decide whether it can be
//    filled / can be empty in some placement consistent with the cells
//    already known, and force the cells that only allow one value.
//    Segment fillability is tested in O(1) with prefix sums, so a line
//    solve costs O(n * k).
//  * Propagation to a fixed point over all rows and columns, driven by
//    dirty flags: a search node only re-solves the lines its branch
//    touched.
//  * Deterministic backtracking search when propagation stalls: branch on
//    the line with the fewest consistent placements (enumerated when that
//    count is small), otherwise branch on a single cell of the most
//    constrained line. Filled is tried before empty, placements in
//    lexicographic order of block starts.
//  * The search is budgeted by counted work (line solves), never by the
//    wall clock, so two executions of the program produce identical output.
//    A puzzle that exhausts its budget is answered with its partial grid
//    (valid format, zero points) so the other puzzles still score.
//
// Entry point: node main.ts, reads /input/<id>/puzzle.txt (or
// MAKEFUN_INPUT_DIR), writes /output/<id>/solution.txt (or
// MAKEFUN_OUTPUT_DIR).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

// ---------------------------------------------------------------------------
// Line solver (forward/backward DP over block placements)
// ---------------------------------------------------------------------------

// Scratch buffers reused across line solves. Sized on first use.
let fBuf: Uint8Array | null = null;
let gBuf: Uint8Array | null = null;
let cntBuf: Uint32Array | null = null;
let emptyPref: Uint16Array | null = null;
let filledPref: Uint16Array | null = null;
let canFillBuf: Uint8Array | null = null;
let diffBuf: Int16Array | null = null;

function ensureScratch(n: number, k: number): void {
  const need = (n + 1) * (k + 1);
  if (!fBuf || fBuf.length < need) {
    fBuf = new Uint8Array(need * 2);
    gBuf = new Uint8Array(need * 2);
    cntBuf = new Uint32Array(need * 2);
  }
  if (!emptyPref || emptyPref.length < n + 1) {
    emptyPref = new Uint16Array(n + 2);
    filledPref = new Uint16Array(n + 2);
  }
  if (!canFillBuf || canFillBuf.length < n) canFillBuf = new Uint8Array(n * 2);
  if (!diffBuf || diffBuf.length < n + 1) diffBuf = new Int16Array(n + 2);
}

// Solves one line in place.
//   cells: length n, values UNKNOWN/FILLED/EMPTY.
//   clue: block lengths.
// Returns: 0 = no change, 1 = some cells forced, -1 = contradiction
// (no placement is consistent with the known cells).
// `stats` counts work for the deterministic budget.
function solveLine(
  cells: Int8Array,
  n: number,
  clue: number[],
  stats: { work: number },
): number {
  stats.work++;
  const k = clue.length;
  ensureScratch(n, k);
  const f = fBuf!;
  const g = gBuf!;
  const stride = k + 1;
  const ep = emptyPref!;
  const fp = filledPref!;
  ep[0] = 0;
  fp[0] = 0;
  for (let i = 0; i < n; i++) {
    ep[i + 1] = ep[i] + (cells[i] === EMPTY ? 1 : 0);
    fp[i + 1] = fp[i] + (cells[i] === FILLED ? 1 : 0);
  }
  // Segment [a, b) has no EMPTY cell iff ep[b] === ep[a]; no FILLED iff fp[b] === fp[a].

  // f[i][j]: first j blocks placeable within cells [0, i).
  f.fill(0, 0, (n + 1) * stride);
  f[0] = 1;
  for (let i = 1; i <= n; i++) {
    if (cells[i - 1] !== FILLED) {
      for (let j = 0; j <= k; j++) f[i * stride + j] = f[(i - 1) * stride + j];
    }
    for (let j = 1; j <= k; j++) {
      const b = clue[j - 1]!;
      if (i < b) continue;
      if (ep[i] !== ep[i - b]) continue; // block cells must be fillable
      if (i - b === 0) {
        if (j === 1) f[i * stride + j] = 1;
      } else if (cells[i - b - 1] !== FILLED && f[(i - b - 1) * stride + (j - 1)]) {
        f[i * stride + j] = 1;
      }
    }
  }
  if (!f[n * stride + k]) return -1;

  // g[i][j]: last j blocks placeable within cells [i, n).
  g.fill(0, 0, (n + 1) * stride);
  g[n * stride] = 1;
  for (let i = n - 1; i >= 0; i--) {
    if (cells[i] !== FILLED) {
      for (let j = 0; j <= k; j++) g[i * stride + j] = g[(i + 1) * stride + j];
    }
    for (let j = 1; j <= k; j++) {
      const b = clue[k - j]!;
      if (i + b > n) continue;
      if (ep[i + b] !== ep[i]) continue;
      if (i + b === n) {
        if (j === 1) g[i * stride + j] = 1;
      } else if (cells[i + b] !== FILLED && g[(i + b + 1) * stride + (j - 1)]) {
        g[i * stride + j] = 1;
      }
    }
  }

  // For each unknown cell, can it be filled / can it be empty?
  // A block's valid starts (segment fillable, separator empty, prefix and
  // suffix feasible) are computed once; a cell can be filled iff some
  // valid start covers it.
  const canFillCell = canFillBuf!;
  canFillCell.fill(0, 0, n);
  const diff = diffBuf!;
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const b = clue[j]!;
    for (let s = 0; s + b <= n; s++) {
      if (ep[s + b] !== ep[s]) continue;
      const before = s === 0 ? j === 0 : cells[s - 1] !== FILLED && !!f[(s - 1) * stride + j];
      if (!before) continue;
      const e = s + b;
      const after = e === n ? j === k - 1 : cells[e] !== FILLED && !!g[(e + 1) * stride + (k - j - 1)];
      if (!after) continue;
      diff[s]++;
      diff[e]--;
    }
  }
  let run = 0;
  for (let p = 0; p < n; p++) {
    run += diff[p];
    if (run > 0) canFillCell[p] = 1;
  }
  let changed = 0;
  for (let p = 0; p < n; p++) {
    if (cells[p] !== UNKNOWN) continue;
    const canFill = !!canFillCell[p];
    let canEmpty = false;
    for (let j = 0; j <= k && !canEmpty; j++) {
      if (f[p * stride + j] && g[(p + 1) * stride + (k - j)]) canEmpty = true;
    }
    if (!canFill && !canEmpty) return -1;
    if (!canFill) { cells[p] = EMPTY; changed = 1; }
    else if (!canEmpty) { cells[p] = FILLED; changed = 1; }
  }
  return changed;
}

// Counts consistent placements of a line, capped at cap+1 (a result
// > cap means "more than cap").
function countPlacements(
  cells: Int8Array,
  n: number,
  clue: number[],
  cap: number,
  stats: { work: number },
): number {
  stats.work++;
  const k = clue.length;
  ensureScratch(n, k);
  const c = cntBuf!;
  const stride = k + 1;
  const ep = emptyPref!;
  ep[0] = 0;
  for (let i = 0; i < n; i++) ep[i + 1] = ep[i] + (cells[i] === EMPTY ? 1 : 0);
  c.fill(0, 0, (n + 1) * stride);
  c[0] = 1;
  for (let i = 1; i <= n; i++) {
    if (cells[i - 1] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        const v = c[(i - 1) * stride + j];
        c[i * stride + j] = v > cap ? cap + 1 : v;
      }
    }
    for (let j = 1; j <= k; j++) {
      const b = clue[j - 1]!;
      if (i < b) continue;
      if (ep[i] !== ep[i - b]) continue;
      let add = 0;
      if (i - b === 0) {
        if (j === 1) add = 1;
      } else if (cells[i - b - 1] !== FILLED) {
        add = c[(i - b - 1) * stride + (j - 1)];
      }
      if (add) {
        const v = c[i * stride + j] + add;
        c[i * stride + j] = v > cap ? cap + 1 : v;
      }
    }
  }
  return c[n * stride + k];
}

// Enumerates all placements of a line consistent with `cells`, in
// lexicographic order of block starts. Each placement is written into
// `out` (FILLED/EMPTY per cell) and handed to `fn`; stops early when
// `fn` returns false. At most `limit` placements.
function enumPlacements(
  cells: Int8Array,
  n: number,
  clue: number[],
  limit: number,
  out: Int8Array,
  fn: (placement: Int8Array) => boolean,
): void {
  const k = clue.length;
  let emitted = 0;
  const rec = (block: number, pos: number): boolean => {
    if (emitted >= limit) return false;
    if (block === k) {
      for (let p = pos; p < n; p++) {
        if (cells[p] === FILLED) return true;
        out[p] = EMPTY;
      }
      emitted++;
      return fn(out);
    }
    const b = clue[block]!;
    let minEnd = n;
    for (let j = block + 1; j < k; j++) minEnd -= clue[j]! + 1;
    minEnd -= b;
    for (let s = pos; s <= minEnd; s++) {
      let ok = true;
      for (let p = pos; p < s; p++) {
        if (cells[p] === FILLED) { ok = false; break; }
        out[p] = EMPTY;
      }
      if (!ok) return true; // a filled cell blocks every later start too
      for (let p = s; p < s + b; p++) {
        if (cells[p] === EMPTY) { ok = false; break; }
      }
      if (!ok) continue;
      for (let p = s; p < s + b; p++) out[p] = FILLED;
      if (s + b < n) {
        if (cells[s + b] === FILLED) continue;
        out[s + b] = EMPTY;
      }
      if (!rec(block + 1, s + b + 1)) return false;
    }
    return true;
  };
  rec(0, 0);
}

// ---------------------------------------------------------------------------
// Whole-grid propagation + search
// ---------------------------------------------------------------------------

interface Solver {
  puzzle: Puzzle;
  grid: Int8Array; // UNKNOWN/FILLED/EMPTY, row-major
  stats: { work: number; nodes?: number; maxDepth?: number };
  budget: number; // max work units for this puzzle
}

function lineCells(s: Solver, isRow: boolean, idx: number, out: Int8Array): number {
  const { width, height } = s.puzzle;
  if (isRow) {
    const n = width;
    for (let x = 0; x < n; x++) out[x] = s.grid[idx * width + x]!;
    return n;
  }
  const n = height;
  for (let y = 0; y < n; y++) out[y] = s.grid[y * width + idx]!;
  return n;
}

function writeLine(s: Solver, isRow: boolean, idx: number, cells: Int8Array, n: number): void {
  const { width } = s.puzzle;
  if (isRow) {
    for (let x = 0; x < n; x++) s.grid[idx * width + x] = cells[x]!;
  } else {
    for (let y = 0; y < n; y++) s.grid[y * width + idx] = cells[y]!;
  }
}

// Propagate line solving to a fixed point, starting from the given dirty
// lines (null = all lines dirty). Returns 'solved' | 'stuck' |
// 'contradiction' | 'budget' (work budget exceeded; not a contradiction).
function propagate(
  s: Solver,
  initRows: Uint8Array | null,
  initCols: Uint8Array | null,
): string {
  const { width, height, rows, cols } = s.puzzle;
  const rowDirty = initRows ?? new Uint8Array(height).fill(1);
  const colDirty = initCols ?? new Uint8Array(width).fill(1);
  const buf = new Int8Array(Math.max(width, height));
  const before = new Int8Array(Math.max(width, height));
  for (;;) {
    if (s.stats.work > s.budget) return 'budget';
    let anyDirty = false;
    for (let y = 0; y < height; y++) {
      if (!rowDirty[y]) continue;
      rowDirty[y] = 0;
      const n = lineCells(s, true, y, buf);
      for (let x = 0; x < n; x++) before[x] = buf[x];
      const r = solveLine(buf, n, rows[y]!, s.stats);
      if (r < 0) return 'contradiction';
      if (r > 0) {
        writeLine(s, true, y, buf, n);
        for (let x = 0; x < width; x++) {
          if (before[x] !== buf[x]) { colDirty[x] = 1; anyDirty = true; }
        }
      }
    }
    for (let x = 0; x < width; x++) {
      if (!colDirty[x]) continue;
      colDirty[x] = 0;
      const n = lineCells(s, false, x, buf);
      for (let y = 0; y < n; y++) before[y] = buf[y];
      const r = solveLine(buf, n, cols[x]!, s.stats);
      if (r < 0) return 'contradiction';
      if (r > 0) {
        writeLine(s, false, x, buf, n);
        for (let y = 0; y < height; y++) {
          if (before[y] !== buf[y]) { rowDirty[y] = 1; anyDirty = true; }
        }
      }
    }
    if (!anyDirty) break;
  }
  for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// Line analysis for branching: for every line with unknown cells, count
// its consistent placements (capped). Returns the best line plus candidate
// cells for probing (unknown cells of the most constrained lines).
interface LineInfo {
  bestIsRow: boolean;
  bestIdx: number;
  bestCount: number;
  candidates: number[]; // flat grid indices
}

const COUNT_CAP = 1_000_000;
const ENUM_CAP = 4096;

function analyzeLines(s: Solver): LineInfo {
  const { width, height, rows, cols } = s.puzzle;
  const buf = new Int8Array(Math.max(width, height));
  const scored: { isRow: boolean; idx: number; count: number; unk: number }[] = [];
  for (let y = 0; y < height; y++) {
    const n = lineCells(s, true, y, buf);
    let unk = 0;
    for (let p = 0; p < n; p++) if (buf[p] === UNKNOWN) unk++;
    if (unk === 0) continue;
    const c = countPlacements(buf, n, rows[y]!, COUNT_CAP, s.stats);
    scored.push({ isRow: true, idx: y, count: c, unk });
  }
  for (let x = 0; x < width; x++) {
    const n = lineCells(s, false, x, buf);
    let unk = 0;
    for (let p = 0; p < n; p++) if (buf[p] === UNKNOWN) unk++;
    if (unk === 0) continue;
    const c = countPlacements(buf, n, cols[x]!, COUNT_CAP, s.stats);
    scored.push({ isRow: false, idx: x, count: c, unk });
  }
  scored.sort((a, b) => (a.count - b.count) || (a.unk - b.unk));
  const best = scored[0]!;
  const candidates: number[] = [];
  for (const line of scored) {
    if (candidates.length >= 48) break;
    const n = lineCells(s, line.isRow, line.idx, buf);
    for (let p = 0; p < n && candidates.length < 48; p++) {
      if (buf[p] !== UNKNOWN) continue;
      const gi = line.isRow ? line.idx * width + p : p * width + line.idx;
      candidates.push(gi);
    }
  }
  return { bestIsRow: best.isRow, bestIdx: best.idx, bestCount: best.count, candidates };
}

// Probing: for each candidate unknown cell, try both values with
// propagation. A value that contradicts forces the other value in `s`.
// Returns 'solved' | 'stuck' | 'contradiction' | 'budget'.
// Mutates s when values are forced.
function probe(s: Solver, candidates: number[]): string {
  const { width, height } = s.puzzle;
  for (let round = 0; round < 3; round++) {
    let forced = 0;
    for (const gi of candidates) {
      if (s.grid[gi] !== UNKNOWN) continue;
      if (s.stats.work > s.budget) return 'budget';
      const y = Math.floor(gi / width);
      const x = gi % width;
      let fillOk = true;
      let emptyOk = true;
      for (const value of [FILLED, EMPTY]) {
        const t: Solver = { puzzle: s.puzzle, grid: s.grid.slice(), stats: s.stats, budget: s.budget };
        t.grid[gi] = value;
        const rd = new Uint8Array(height);
        const cd = new Uint8Array(width);
        rd[y] = 1;
        cd[x] = 1;
        const st = propagate(t, rd, cd);
        if (st === 'solved') {
          s.grid.set(t.grid);
          return 'solved';
        }
        if (st === 'contradiction') {
          if (value === FILLED) fillOk = false; else emptyOk = false;
        }
        // 'budget' in a trial means "unknown": no forcing from this trial.
      }
      if (!fillOk && !emptyOk) return 'contradiction';
      if (!fillOk || !emptyOk) {
        s.grid[gi] = fillOk ? FILLED : EMPTY;
        forced++;
        const rd = new Uint8Array(height);
        const cd = new Uint8Array(width);
        rd[y] = 1;
        cd[x] = 1;
        const st = propagate(s, rd, cd);
        if (st === 'solved') return 'solved';
        if (st === 'contradiction') return 'contradiction';
        if (st === 'budget') return 'budget';
      }
    }
    if (forced === 0) break;
  }
  for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

// Recursive search. The grid is at a fixed point on entry.
// Returns a solved grid (Int8Array) or null.
function search(s: Solver, depth: number): Int8Array | null {
  if (s.stats.work > s.budget) return null;
  if (depth > 600) return null;
  s.stats.nodes = (s.stats.nodes ?? 0) + 1;
  if (depth > (s.stats.maxDepth ?? 0)) s.stats.maxDepth = depth;
  let solved = true;
  for (let i = 0; i < s.grid.length; i++) {
    if (s.grid[i] === UNKNOWN) { solved = false; break; }
  }
  if (solved) return s.grid;

  const { width, height, rows, cols } = s.puzzle;
  const buf = new Int8Array(Math.max(width, height));

  let info = analyzeLines(s);
  if (info.bestCount <= 1) return null; // stuck but no line has >1 placement

  // Probe shallow nodes: forcing values here prunes the whole subtree.
  if (depth <= Number(process.env.MAKEFUN_PROBE_DEPTH ?? 3)) {
    const pr = probe(s, info.candidates);
    if (pr === 'solved') return s.grid;
    if (pr === 'contradiction' || pr === 'budget') return pr === 'budget' ? null : null;
    // Recompute the branching line after probing forced cells.
    solved = true;
    for (let i = 0; i < s.grid.length; i++) {
      if (s.grid[i] === UNKNOWN) { solved = false; break; }
    }
    if (solved) return s.grid;
    info = analyzeLines(s);
    if (info.bestCount <= 1) return null;
  }

  const { bestIsRow, bestIdx, bestCount } = info;
  const clue = bestIsRow ? rows[bestIdx]! : cols[bestIdx]!;
  const n = lineCells(s, bestIsRow, bestIdx, buf);
  const line = buf.slice(0, n);

  if (bestCount <= ENUM_CAP) {
    // Branch over the line's placements.
    const placement = new Int8Array(n);
    let result: Int8Array | null = null;
    enumPlacements(line, n, clue, ENUM_CAP, placement, (pl) => {
      const child: Solver = {
        puzzle: s.puzzle,
        grid: s.grid.slice(),
        stats: s.stats,
        budget: s.budget,
      };
      // Dirty the perpendicular lines crossing cells this placement sets.
      const rowDirty = new Uint8Array(height);
      const colDirty = new Uint8Array(width);
      for (let p = 0; p < n; p++) {
        if (bestIsRow) {
          if (child.grid[bestIdx * width + p] !== pl[p]) colDirty[p] = 1;
        } else if (child.grid[p * width + bestIdx] !== pl[p]) {
          rowDirty[p] = 1;
        }
      }
      writeLine(child, bestIsRow, bestIdx, pl, n);
      const status = propagate(child, rowDirty, colDirty);
      if (status === 'solved') { result = child.grid; return false; }
      if (status === 'stuck') {
        const r = search(child, depth + 1);
        if (r) { result = r; return false; }
      }
      return s.stats.work <= s.budget;
    });
    return result;
  }

  // Too many placements: branch on one unknown cell of this line, chosen
  // so the filled/empty placement counts split as evenly as possible.
  // A count of 0 under one value forces the other value outright.
  const unknownPos: number[] = [];
  for (let p = 0; p < n; p++) if (line[p] === UNKNOWN) unknownPos.push(p);
  const trials = unknownPos.length > 10
    ? unknownPos.filter((_, i) => i % Math.ceil(unknownPos.length / 10) === 0).slice(0, 10)
    : unknownPos;
  let bestPos = -1;
  let bestScore = Infinity;
  let bestFirst: number = FILLED;
  let bestCF = 0;
  let bestCE = 0;
  for (const p of trials) {
    const probeLine = line.slice();
    probeLine[p] = FILLED;
    const cF = countPlacements(probeLine, n, clue, COUNT_CAP * 8, s.stats);
    probeLine[p] = EMPTY;
    const cE = countPlacements(probeLine, n, clue, COUNT_CAP * 8, s.stats);
    if (cF === 0 || cE === 0) {
      // Forced outright by this line alone.
      const value = cF === 0 ? EMPTY : FILLED;
      s.grid[bestIsRow ? bestIdx * width + p : p * width + bestIdx] = value;
      const rd = new Uint8Array(height);
      const cd = new Uint8Array(width);
      if (bestIsRow) { rd[bestIdx] = 1; cd[p] = 1; } else { cd[bestIdx] = 1; rd[p] = 1; }
      const st = propagate(s, rd, cd);
      if (st === 'solved') return s.grid;
      if (st === 'contradiction' || st === 'budget') return null;
      return search(s, depth);
    }
    const score = Math.max(cF, cE);
    if (score < bestScore) {
      bestScore = score; bestPos = p; bestCF = cF; bestCE = cE;
      bestFirst = cF >= cE ? FILLED : EMPTY;
    }
  }
  if (bestPos < 0) return null;
  const gi = bestIsRow
    ? bestIdx * width + bestPos
    : bestPos * width + bestIdx;
  const order = bestFirst === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED];
  for (const value of order) {
    const child: Solver = {
      puzzle: s.puzzle,
      grid: s.grid.slice(),
      stats: s.stats,
      budget: s.budget,
    };
    child.grid[gi] = value;
    const rowDirty = new Uint8Array(height);
    const colDirty = new Uint8Array(width);
    if (bestIsRow) { rowDirty[bestIdx] = 1; colDirty[bestPos] = 1; }
    else { colDirty[bestIdx] = 1; rowDirty[bestPos] = 1; }
    const status = propagate(child, rowDirty, colDirty);
    if (status === 'solved') return child.grid;
    if (status === 'stuck') {
      const r = search(child, depth + 1);
      if (r) return r;
    }
    if (s.stats.work > s.budget) return null;
  }
  return null;
}

function solvePuzzle(puzzle: Puzzle, budget: number): { grid: Int8Array; solved: boolean; work: number } {
  const solver: Solver = {
    puzzle,
    grid: new Int8Array(puzzle.width * puzzle.height),
    stats: { work: 0 },
    budget,
  };
  const status = propagate(solver, null, null);
  if (process.env.MAKEFUN_DEBUG) {
    let unk = 0;
    for (let i = 0; i < solver.grid.length; i++) if (solver.grid[i] === UNKNOWN) unk++;
    console.error(`  ${puzzle.width}x${puzzle.height}: after propagation unknowns=${unk} work=${solver.stats.work}`);
    // Show the smallest placement counts at the root.
    const info = analyzeLines(solver);
    console.error(`  root best line: ${info.bestIsRow ? 'row' : 'col'} ${info.bestIdx} count=${info.bestCount}`);
  }
  if (status === 'solved') return { grid: solver.grid, solved: true, work: solver.stats.work };
  if (status === 'contradiction') return { grid: solver.grid, solved: false, work: solver.stats.work };
  const result = search(solver, 0);
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`  nodes=${solver.stats.nodes ?? 0} maxDepth=${solver.stats.maxDepth ?? 0} work=${solver.stats.work}`);
  }
  if (result) return { grid: result, solved: true, work: solver.stats.work };
  return { grid: solver.grid, solved: false, work: solver.stats.work };
}

// ---------------------------------------------------------------------------
// Main: solve every instance in the input directory.
// Work budget: counted line solves, split across instances by size so a
// single hard puzzle cannot starve the rest. The total budget is fixed, so
// runtime is bounded and deterministic.
// ---------------------------------------------------------------------------

const INPUT = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Total work budget for the whole set (line solves + placement counts).
// Sized so a full run stays well inside the 60 s wall on one CPU:
// ~16 microseconds per counted unit on this machine.
const TOTAL_BUDGET = Number(process.env.MAKEFUN_TOTAL_BUDGET ?? 1_500_000);

const ids = readdirSync(INPUT).sort();
const puzzles: { id: string; puzzle: Puzzle }[] = ids.map((id) => ({
  id,
  puzzle: parsePuzzle(readFileSync(join(INPUT, id, 'puzzle.txt'), 'utf8')),
}));
const totalCells = puzzles.reduce((a, p) => a + p.puzzle.width * p.puzzle.height, 0);

let spent = 0;
for (const { id, puzzle } of puzzles) {
  const cells = puzzle.width * puzzle.height;
  // Share of the remaining budget, proportional to size, with a floor.
  const share = Math.max(
    60_000,
    Math.floor((TOTAL_BUDGET - spent) * (cells / Math.max(1, totalCells))),
  );
  const { grid, solved, work } = solvePuzzle(puzzle, share);
  spent += work;
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`${id}: ${puzzle.width}x${puzzle.height} solved=${solved} work=${work} budget=${share} spent=${spent}`);
  }
  const lines: string[] = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) {
      const v = grid[y * puzzle.width + x]!;
      row += v === FILLED ? '#' : '.';
    }
    lines.push(row);
  }
  mkdirSync(join(OUTPUT, id), { recursive: true });
  writeFileSync(join(OUTPUT, id, 'solution.txt'), lines.join('\n') + '\n');
}
