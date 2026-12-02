// Nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026".
//
// Strategy: exact line solving by dynamic programming, driven to a fixed point
// through a dirty-line queue; full probing at every stuck node (try both
// values of every unknown cell — one side contradicting forces the other);
// then depth-first backtracking, branching over the whole placement list of
// the line with the fewest consistent placements, falling back to a single
// cell from the line with the fewest unknown cells. Everything is
// deterministic: fixed iteration orders, node/work counters as the only
// budgets, no clock, no randomness, no environment-driven variation in the
// answers.
//
// Usage (as graded): node main.ts reads /input/<id>/puzzle.txt and writes
// /output/<id>/solution.txt. MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR override
// the directories, as in the kit starter, for local runs.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Deterministic work budgets, all counts, never the wall clock, so two
// runs always agree. Node caps apply per search attempt; work caps per
// attempt too. The driver sums attempts in its own totals.
const SYS_NODE_LIMIT = 1500;
const RND_NODE_LIMIT = 1500;
const RND_ATTEMPTS = 2;
const MAX_WORK_PER_ATTEMPT = 2000000;
// Full probing only pays on smaller grids: on the 60-70 ones it forces
// about one cell per sixteen thousand propagations, so skip it there.
const PROBE_MAX_CELLS = 2500;
// Placement counting caps at this value: a line with more placements than
// this is never chosen for line branching.
const COUNT_CAP = 64;
// Line branching only runs on lines with at most this many placements.
const ENUM_CAP = 16;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const raw = text.split('\n');
  const head = raw[0]!.trim().split(/\s+/).map(Number);
  const width = head[0]!;
  const height = head[1]!;
  const readClue = (line: string | undefined): number[] => {
    const t = (line ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  for (let r = 0; r < height; r++) rows.push(readClue(raw[1 + r]));
  const cols: number[][] = [];
  for (let c = 0; c < width; c++) cols.push(readClue(raw[1 + height + c]));
  return { width, height, rows, cols };
}

// One nonogram, solved by propagation plus backtracking.
class Solver {
  readonly width: number;
  readonly height: number;
  readonly rowClues: number[][];
  readonly colClues: number[][];
  grid: Int8Array;
  nodes = 0;
  work = 0;
  totalNodes = 0;
  totalWork = 0;
  maxDepth = 0;
  aborted = false;
  nodeLimit = SYS_NODE_LIMIT;
  workLimit = MAX_WORK_PER_ATTEMPT;
  // Full probing pays only on smaller grids (see PROBE_MAX_CELLS).
  readonly useProbe: boolean;
  // Deterministic pseudo-random state (xorshift32), fixed seeds only: two
  // runs always agree. Used by the randomized-restart phase.
  rngState = 0x12345678;

  // Scratch buffers, sized once for the largest line and the longest clue.
  private readonly maxLen: number;
  private readonly maxBlocks: number;
  private readonly stride: number;
  private readonly fwd: Uint8Array;
  private readonly bwd: Uint8Array;
  private readonly cnt: Uint32Array;
  private readonly emptyPref: Int32Array;
  private readonly filledPref: Int32Array;
  private readonly lineBuf: Int8Array;
  private readonly forcedBuf: Int8Array;
  private readonly canFillBuf: Uint8Array;
  private readonly canEmptyBuf: Uint8Array;
  // Reused propagation scratch: allocating these per call would dominate
  // when probing makes hundreds of thousands of calls.
  private readonly rowDirtyScratch: Uint8Array;
  private readonly colDirtyScratch: Uint8Array;
  private readonly queueScratch: number[];

  constructor(puzzle: Puzzle) {
    this.width = puzzle.width;
    this.height = puzzle.height;
    this.rowClues = puzzle.rows;
    this.colClues = puzzle.cols;
    this.grid = new Int8Array(puzzle.width * puzzle.height);
    this.useProbe = puzzle.width * puzzle.height <= PROBE_MAX_CELLS;
    this.maxLen = Math.max(puzzle.width, puzzle.height);
    let blocks = 0;
    for (const clue of [...puzzle.rows, ...puzzle.cols]) {
      if (clue.length > blocks) blocks = clue.length;
    }
    this.maxBlocks = blocks;
    this.stride = blocks + 1;
    const size = (this.maxLen + 1) * this.stride;
    this.fwd = new Uint8Array(size);
    this.bwd = new Uint8Array(size);
    this.cnt = new Uint32Array(size);
    this.emptyPref = new Int32Array(this.maxLen + 1);
    this.filledPref = new Int32Array(this.maxLen + 1);
    this.lineBuf = new Int8Array(this.maxLen);
    this.forcedBuf = new Int8Array(this.maxLen);
    this.canFillBuf = new Uint8Array(this.maxLen);
    this.canEmptyBuf = new Uint8Array(this.maxLen);
    this.rowDirtyScratch = new Uint8Array(puzzle.height);
    this.colDirtyScratch = new Uint8Array(puzzle.width);
    this.queueScratch = [];
  }

  // Analyse one line (cells[0..n), clue blocks). Fills forcedBuf[i] with
  // FILLED / EMPTY when the cell is the same in every placement consistent
  // with the known cells, else 0. Also fills canFillBuf / canEmptyBuf.
  // Returns true when the line has no consistent placement at all.
  private analyseLine(cells: Int8Array, n: number, clue: number[]): boolean {
    const k = clue.length;
    const s = this.stride;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const ep = this.emptyPref;
    ep[0] = 0;
    for (let i = 0; i < n; i++) ep[i + 1] = ep[i] + (cells[i] === EMPTY ? 1 : 0);
    for (let i = 0; i <= n; i++) {
      for (let j = 0; j <= k; j++) {
        fwd[i * s + j] = 0;
        bwd[i * s + j] = 0;
      }
    }
    // Forward: fwd[i][j] = first j blocks fit inside the first i cells.
    fwd[0] = 1;
    for (let i = 1; i <= n; i++) {
      fwd[i * s] = fwd[(i - 1) * s] && cells[i - 1] !== FILLED ? 1 : 0;
    }
    for (let j = 1; j <= k; j++) {
      const b = clue[j - 1]!;
      for (let i = 0; i <= n; i++) {
        let v = 0;
        if (i > 0 && fwd[(i - 1) * s + j] && cells[i - 1] !== FILLED) {
          v = 1;
        } else if (
          i >= b &&
          ep[i] - ep[i - b] === 0 &&
          ((i - b === 0 && j === 1) ||
            (i - b > 0 &&
              cells[i - b - 1] !== FILLED &&
              fwd[(i - b - 1) * s + j - 1]))
        ) {
          v = 1;
        }
        fwd[i * s + j] = v;
      }
    }
    if (!fwd[n * s + k]) return true;
    // Backward: bwd[i][j] = blocks j..k-1 fit inside cells i..n-1.
    bwd[n * s + k] = 1;
    for (let i = n - 1; i >= 0; i--) {
      bwd[i * s + k] = bwd[(i + 1) * s + k] && cells[i] !== FILLED ? 1 : 0;
    }
    for (let j = k - 1; j >= 0; j--) {
      const b = clue[j]!;
      for (let i = n - 1; i >= 0; i--) {
        let v = 0;
        if (bwd[(i + 1) * s + j] && cells[i] !== FILLED) {
          v = 1;
        } else if (
          i + b <= n &&
          ep[i + b] - ep[i] === 0 &&
          ((i + b === n && j === k - 1) ||
            (i + b < n &&
              cells[i + b] !== FILLED &&
              bwd[(i + b + 1) * s + j + 1]))
        ) {
          v = 1;
        }
        bwd[i * s + j] = v;
      }
    }
    // Per-cell possibilities from the two tables.
    const canFill = this.canFillBuf;
    const canEmpty = this.canEmptyBuf;
    const forced = this.forcedBuf;
    for (let i = 0; i < n; i++) {
      let empty = 0;
      if (cells[i] !== FILLED) {
        for (let j = 0; j <= k; j++) {
          if (fwd[i * s + j] && bwd[(i + 1) * s + j]) {
            empty = 1;
            break;
          }
        }
      }
      let fill = 0;
      if (cells[i] !== EMPTY) {
        for (let j = 0; j < k && !fill; j++) {
          const b = clue[j]!;
          const lo = Math.max(0, i - b + 1);
          const hi = Math.min(i, n - b);
          for (let st = lo; st <= hi; st++) {
            if (ep[st + b] - ep[st] !== 0) continue;
            const before =
              st === 0
                ? j === 0
                : cells[st - 1] !== FILLED && fwd[(st - 1) * s + j] === 1;
            if (!before) continue;
            const after =
              st + b === n
                ? j + 1 === k
                : cells[st + b] !== FILLED && bwd[(st + b + 1) * s + j + 1] === 1;
            if (after) {
              fill = 1;
              break;
            }
          }
        }
      }
      canFill[i] = fill;
      canEmpty[i] = empty;
      if (fill && !empty) forced[i] = FILLED;
      else if (empty && !fill) forced[i] = EMPTY;
      else if (!fill && !empty) return true;
      else forced[i] = 0;
    }
    return false;
  }

  // Propagate forced cells until no line changes any more. Returns false on
  // contradiction. Only lines touched by a change are re-solved. `seeds` is
  // null to dirty every line (the first call on a fresh grid), or the list
  // of grid indices whose row and column start dirty: a search child
  // therefore re-solves only the lines its guess touched, plus whatever
  // they change. When `trail` is given, every index this call sets is
  // pushed onto it, so the caller can undo the call by resetting those
  // cells to unknown (cells only ever go unknown -> known here).
  private propagate(seeds: number[] | null, trail: number[] | null = null): boolean {
    this.work++;
    const w = this.width;
    const h = this.height;
    const rowDirty = this.rowDirtyScratch;
    const colDirty = this.colDirtyScratch;
    rowDirty.fill(0);
    colDirty.fill(0);
    const queue = this.queueScratch;
    queue.length = 0;
    if (seeds === null) {
      rowDirty.fill(1);
      colDirty.fill(1);
      for (let r = 0; r < h; r++) queue.push(r);
      for (let c = 0; c < w; c++) queue.push(h + c);
    } else {
      for (const cell of seeds) {
        const r = Math.floor(cell / w);
        const c = cell % w;
        if (!rowDirty[r]) {
          rowDirty[r] = 1;
          queue.push(r);
        }
        if (!colDirty[c]) {
          colDirty[c] = 1;
          queue.push(h + c);
        }
      }
    }
    let head = 0;
    while (head < queue.length) {
      const id = queue[head++]!;
      if (id < h) {
        rowDirty[id] = 0;
        for (let c = 0; c < w; c++) this.lineBuf[c] = this.grid[id * w + c]!;
        if (this.analyseLine(this.lineBuf, w, this.rowClues[id]!)) return false;
        for (let c = 0; c < w; c++) {
          const f = this.forcedBuf[c]!;
          if (f !== 0 && this.grid[id * w + c] !== f) {
            this.grid[id * w + c] = f;
            if (trail) trail.push(id * w + c);
            if (!colDirty[c]) {
              colDirty[c] = 1;
              queue.push(h + c);
            }
          }
        }
      } else {
        const c = id - h;
        colDirty[c] = 0;
        for (let r = 0; r < h; r++) this.lineBuf[r] = this.grid[r * w + c]!;
        if (this.analyseLine(this.lineBuf, h, this.colClues[c]!)) return false;
        for (let r = 0; r < h; r++) {
          const f = this.forcedBuf[r]!;
          if (f !== 0 && this.grid[r * w + c] !== f) {
            this.grid[r * w + c] = f;
            if (trail) trail.push(r * w + c);
            if (!rowDirty[r]) {
              rowDirty[r] = 1;
              queue.push(r);
            }
          }
        }
      }
    }
    return true;
  }

  private isSolved(): boolean {
    for (let i = 0; i < this.grid.length; i++) {
      if (this.grid[i] === UNKNOWN) return false;
    }
    return true;
  }

  // The most constrained line: {row, col} with col -1 for a row, row -1 for
  // a column. Fewest unknown cells wins; rows first, lowest index wins.
  private branchLine(): { row: number; col: number } | null {
    const w = this.width;
    const h = this.height;
    let bestUnknown = Infinity;
    let bestRow = -1;
    let bestCol = -1;
    for (let r = 0; r < h; r++) {
      let unknown = 0;
      for (let c = 0; c < w; c++) if (this.grid[r * w + c] === UNKNOWN) unknown++;
      if (unknown > 0 && unknown < bestUnknown) {
        bestUnknown = unknown;
        bestRow = r;
        bestCol = -1;
      }
    }
    for (let c = 0; c < w; c++) {
      let unknown = 0;
      for (let r = 0; r < h; r++) if (this.grid[r * w + c] === UNKNOWN) unknown++;
      if (unknown > 0 && unknown < bestUnknown) {
        bestUnknown = unknown;
        bestRow = -1;
        bestCol = c;
      }
    }
    if (bestRow < 0 && bestCol < 0) return null;
    return { row: bestRow, col: bestCol };
  }

  // Number of placements of a line's clue consistent with its known cells,
  // capped at COUNT_CAP. Same dynamic program as analyseLine, counting.
  private countPlacements(cells: Int8Array, n: number, clue: number[]): number {
    const k = clue.length;
    const s = this.stride;
    const cnt = this.cnt;
    const ep = this.emptyPref;
    ep[0] = 0;
    for (let i = 0; i < n; i++) ep[i + 1] = ep[i] + (cells[i] === EMPTY ? 1 : 0);
    for (let i = 0; i <= n; i++) {
      for (let j = 0; j <= k; j++) cnt[i * s + j] = 0;
    }
    cnt[0] = 1;
    for (let i = 1; i <= n; i++) {
      cnt[i * s] = cnt[(i - 1) * s] && cells[i - 1] !== FILLED ? 1 : 0;
    }
    for (let j = 1; j <= k; j++) {
      const b = clue[j - 1]!;
      for (let i = 0; i <= n; i++) {
        let v = 0;
        if (i > 0 && cells[i - 1] !== FILLED) v = cnt[(i - 1) * s + j];
        if (i >= b && ep[i] - ep[i - b] === 0) {
          const before =
            i - b === 0
              ? cnt[j - 1]
              : cells[i - b - 1] !== FILLED
                ? cnt[(i - b - 1) * s + j - 1]
                : 0;
          v += before;
          if (v > COUNT_CAP) v = COUNT_CAP;
        }
        cnt[i * s + j] = v;
      }
    }
    return cnt[n * s + k];
  }

  // Every placement of a line's clue consistent with its known cells, as
  // FILLED/EMPTY arrays (at most ENUM_CAP of them). Walks the blocks left
  // to right, pruning with the backward table analyseLine fills in.
  private enumeratePlacements(
    cells: Int8Array,
    n: number,
    clue: number[],
  ): Int8Array[] {
    const out: Int8Array[] = [];
    if (this.analyseLine(cells, n, clue)) return out;
    const k = clue.length;
    const bwd = this.bwd;
    const s = this.stride;
    const ep = this.emptyPref;
    const fp = this.filledPref;
    fp[0] = 0;
    for (let i = 0; i < n; i++) fp[i + 1] = fp[i] + (cells[i] === FILLED ? 1 : 0);
    const cur = new Int8Array(n).fill(EMPTY);
    const rec = (j: number, pos: number): void => {
      if (out.length >= ENUM_CAP) return;
      if (j === k) {
        if (fp[n] - fp[pos] === 0) out.push(cur.slice());
        return;
      }
      const b = clue[j]!;
      let minTail = 0;
      for (let t = j + 1; t < k; t++) minTail += clue[t]! + 1;
      const lastStart = n - b - minTail;
      for (let st = pos; st <= lastStart; st++) {
        if (ep[st + b] - ep[st] !== 0) continue;
        if (fp[st] - fp[pos] !== 0) continue;
        if (st > 0 && cells[st - 1] === FILLED) continue;
        const after = st + b;
        const afterOk =
          after === n
            ? j + 1 === k
            : cells[after] !== FILLED && bwd[(after + 1) * s + j + 1] === 1;
        if (!afterOk) continue;
        for (let t = st; t < st + b; t++) cur[t] = FILLED;
        rec(j + 1, after + 1);
        for (let t = st; t < st + b; t++) cur[t] = EMPTY;
        if (out.length >= ENUM_CAP) return;
      }
    };
    rec(0, 0);
    return out;
  }

  // The line with the fewest consistent placements (2..ENUM_CAP), with its
  // placements enumerated, or null when no line qualifies. A branch over
  // one whole line fixes far more cells than a branch over one cell.
  private pickLineBranch(): {
    row: number;
    col: number;
    placements: Int8Array[];
  } | null {
    const w = this.width;
    const h = this.height;
    let bestRow = -1;
    let bestCol = -1;
    let bestCount = Infinity;
    for (let r = 0; r < h; r++) {
      let unknown = 0;
      for (let c = 0; c < w; c++) {
        this.lineBuf[c] = this.grid[r * w + c]!;
        if (this.grid[r * w + c] === UNKNOWN) unknown++;
      }
      // Only lines with few unknowns can have few placements; counting the
      // rest would burn a whole dynamic program per line per search node.
      if (unknown === 0 || unknown > 12) continue;
      const count = this.countPlacements(this.lineBuf, w, this.rowClues[r]!);
      if (count >= 2 && count < bestCount) {
        bestCount = count;
        bestRow = r;
        bestCol = -1;
        if (bestCount === 2) break;
      }
    }
    if (bestCount > 2) {
      for (let c = 0; c < w; c++) {
        let unknown = 0;
        for (let r = 0; r < h; r++) {
          this.lineBuf[r] = this.grid[r * w + c]!;
          if (this.grid[r * w + c] === UNKNOWN) unknown++;
        }
        if (unknown === 0 || unknown > 12) continue;
        const count = this.countPlacements(this.lineBuf, h, this.colClues[c]!);
        if (count >= 2 && count < bestCount) {
          bestCount = count;
          bestRow = -1;
          bestCol = c;
          if (bestCount === 2) break;
        }
      }
    }
    if (bestRow < 0 && bestCol < 0) return null;
    if (bestCount > ENUM_CAP) return null;
    let placements: Int8Array[];
    if (bestRow >= 0) {
      for (let c = 0; c < w; c++) this.lineBuf[c] = this.grid[bestRow * w + c]!;
      placements = this.enumeratePlacements(
        this.lineBuf,
        w,
        this.rowClues[bestRow]!,
      );
    } else {
      for (let r = 0; r < h; r++) this.lineBuf[r] = this.grid[r * w + bestCol]!;
      placements = this.enumeratePlacements(
        this.lineBuf,
        h,
        this.colClues[bestCol]!,
      );
    }
    if (placements.length < 2 || placements.length > ENUM_CAP) return null;
    return { row: bestRow, col: bestCol, placements };
  }

  // Write a placement into its line. Returns the grid indices that changed,
  // for seeding the child's propagation.
  private applyPlacement(
    line: { row: number; col: number },
    placement: Int8Array,
  ): number[] {
    const w = this.width;
    const changed: number[] = [];
    if (line.row >= 0) {
      const r = line.row;
      for (let c = 0; c < w; c++) {
        const v = placement[c]!;
        if (this.grid[r * w + c] !== v) {
          this.grid[r * w + c] = v;
          changed.push(r * w + c);
        }
      }
    } else {
      const c = line.col;
      for (let r = 0; r < this.height; r++) {
        const v = placement[r]!;
        if (this.grid[r * w + c] !== v) {
          this.grid[r * w + c] = v;
          changed.push(r * w + c);
        }
      }
    }
    return changed;
  }

  // Try setting one cell to a value and propagating, then undo everything
  // (the cell itself plus the trail the propagation left). Returns whether
  // the trial stayed consistent. Cheap undo: no grid copy is made.
  private tryValue(cell: number, value: number): boolean {
    const trail: number[] = [cell];
    this.grid[cell] = value;
    const ok = this.propagate([cell], trail);
    for (const idx of trail) this.grid[idx] = UNKNOWN;
    return ok;
  }

  // Full probing: scan every unknown cell in row-major order and try both
  // values. When one value contradicts, the other is forced. Repeat whole
  // scans while any cell gets forced. Returns false on contradiction.
  // This finds every one-guess consequence propagation alone misses, which
  // is what cracks these puzzles: their clues are loose, so plain line
  // solving leaves almost the whole grid unknown.
  private probeAll(): boolean {
    for (let pass = 0; pass < 10000; pass++) {
      if (this.work > this.workLimit) {
        this.aborted = true;
        return false;
      }
      let forcedAny = false;
      for (let cell = 0; cell < this.grid.length; cell++) {
        if (this.grid[cell] !== UNKNOWN) continue;
        let forced: number | null = null;
        if (!this.tryValue(cell, FILLED)) {
          forced = EMPTY;
        } else if (!this.tryValue(cell, EMPTY)) {
          forced = FILLED;
        }
        if (forced !== null) {
          this.grid[cell] = forced;
          if (!this.propagate([cell])) return false;
          forcedAny = true;
        }
      }
      if (!forcedAny) return true;
    }
    return true;
  }

  // Next deterministic pseudo-random 32-bit value (xorshift32).
  private nextRandom(): number {
    let x = this.rngState | 0;
    x ^= x << 13;
    x ^= x >>> 17;
    x ^= x << 5;
    this.rngState = x | 0;
    return x >>> 0;
  }

  // A uniformly random unknown cell plus a random value for it, from the
  // seeded generator. Spreads guesses over the whole grid instead of
  // concentrating them on the most constrained line.
  private randomBranch(): { cell: number; value: number } | null {
    let unknown = 0;
    for (let i = 0; i < this.grid.length; i++) {
      if (this.grid[i] === UNKNOWN) unknown++;
    }
    if (unknown === 0) return null;
    const pick = this.nextRandom() % unknown;
    let seen = -1;
    for (let i = 0; i < this.grid.length; i++) {
      if (this.grid[i] !== UNKNOWN) continue;
      seen++;
      if (seen === pick) {
        return {
          cell: i,
          value: this.nextRandom() % 2 === 0 ? FILLED : EMPTY,
        };
      }
    }
    return null;
  }

  // Index of the branch cell: first undecided cell of the line with the
  // fewest unknown cells (rows first, then columns, lowest index wins).
  private chooseBranch(): number {
    const w = this.width;
    const h = this.height;
    const line = this.branchLine();
    if (!line) return -1;
    if (line.row >= 0) {
      const r = line.row;
      for (let c = 0; c < w; c++) this.lineBuf[c] = this.grid[r * w + c]!;
      this.analyseLine(this.lineBuf, w, this.rowClues[r]!);
      for (let c = 0; c < w; c++) {
        if (
          this.grid[r * w + c] === UNKNOWN &&
          this.canFillBuf[c] &&
          this.canEmptyBuf[c]
        ) {
          return r * w + c;
        }
      }
      for (let c = 0; c < w; c++) {
        if (this.grid[r * w + c] === UNKNOWN) return r * w + c;
      }
    } else {
      const c = line.col;
      for (let r = 0; r < h; r++) this.lineBuf[r] = this.grid[r * w + c]!;
      this.analyseLine(this.lineBuf, h, this.colClues[c]!);
      for (let r = 0; r < h; r++) {
        if (
          this.grid[r * w + c] === UNKNOWN &&
          this.canFillBuf[r] &&
          this.canEmptyBuf[r]
        ) {
          return r * w + c;
        }
      }
      for (let r = 0; r < h; r++) {
        if (this.grid[r * w + c] === UNKNOWN) return r * w + c;
      }
    }
    return -1;
  }

  // Depth-first search. `seeds` is null at the root (solve every line) or
  // the grid indices the parent's guess changed: only their rows and
  // columns need re-solving. `depth` gates full probing to the shallow
  // nodes, where it pays: deeper down it costs a full scan per node.
  // `random` switches the branching to seeded-random cells and values, so
  // a restart explores a different corner of the search space instead of
  // re-thrashing the same subtree. Returns a solved grid copy, or null.
  private search(
    seeds: number[] | null,
    depth = 0,
    random = false,
  ): Int8Array | null {
    if (this.aborted) return null;
    this.nodes++;
    if (depth > this.maxDepth) this.maxDepth = depth;
    if (this.nodes > this.nodeLimit || this.work > this.workLimit) {
      this.aborted = true;
      return null;
    }
    if (!this.propagate(seeds)) return null;
    if (this.isSolved()) return this.grid.slice();
    if (!random && depth <= 1 && this.useProbe) {
      if (!this.probeAll()) return null;
      if (this.isSolved()) return this.grid.slice();
    }
    const lineBranch = this.pickLineBranch();
    if (lineBranch) {
      const saved = this.grid.slice();
      for (const placement of lineBranch.placements) {
        this.grid.set(saved);
        const changed = this.applyPlacement(lineBranch, placement);
        if (changed.length === 0) continue;
        const result = this.search(changed, depth + 1, random);
        if (result) return result;
        if (this.aborted) return null;
      }
      this.grid.set(saved);
      return null;
    }
    if (random) {
      const branch = this.randomBranch();
      if (!branch) return null;
      const other = branch.value === FILLED ? EMPTY : FILLED;
      const saved = this.grid.slice();
      this.grid[branch.cell] = branch.value;
      let result = this.search([branch.cell], depth + 1, true);
      if (result) return result;
      if (this.aborted) return null;
      this.grid.set(saved);
      this.grid[branch.cell] = other;
      result = this.search([branch.cell], depth + 1, true);
      if (result) return result;
      this.grid.set(saved);
      return null;
    }
    const cell = this.chooseBranch();
    if (cell < 0) return null;
    const saved = this.grid.slice();
    this.grid[cell] = FILLED;
    let result = this.search([cell], depth + 1, false);
    if (result) return result;
    if (this.aborted) return null;
    this.grid.set(saved);
    this.grid[cell] = EMPTY;
    result = this.search([cell], depth + 1, false);
    if (result) return result;
    this.grid.set(saved);
    return null;
  }

  solve(): { grid: Int8Array; solved: boolean } {
    // Phase 1: systematic search (full probing at shallow nodes, then line
    // placement branching, then single-cell branching).
    let result = this.runAttempt(SYS_NODE_LIMIT, false, 0);
    if (result) return { grid: result, solved: true };
    // Phase 2: randomized restarts. Chronological backtracking thrashes on
    // these loose random puzzles (it reaches contradictions dozens of
    // guesses deep and blames the latest guess); a fresh seeded-random
    // order explores a different corner instead. Seeds are fixed, so two
    // runs always agree.
    for (let attempt = 0; attempt < RND_ATTEMPTS && !result; attempt++) {
      result = this.runAttempt(RND_NODE_LIMIT, true, attempt);
    }
    if (result) return { grid: result, solved: true };
    // Best effort: the line-solved partial grid, unknowns written as empty.
    this.grid.fill(UNKNOWN);
    this.propagate(null);
    return { grid: this.grid.slice(), solved: false };
  }

  // One search attempt from a blank grid. `random` selects seeded-random
  // branching; `attempt` picks the attempt's deterministic seed. Totals
  // accumulate across attempts for the report.
  private runAttempt(
    nodeLimit: number,
    random: boolean,
    attempt: number,
  ): Int8Array | null {
    this.grid.fill(UNKNOWN);
    this.nodes = 0;
    this.work = 0;
    this.maxDepth = 0;
    this.aborted = false;
    this.nodeLimit = nodeLimit;
    this.workLimit = MAX_WORK_PER_ATTEMPT;
    this.rngState = (0x12345678 + attempt * 0x9e3779b9) | 0;
    const result = this.search(null, 0, random);
    this.totalNodes += this.nodes;
    this.totalWork += this.work;
    return result;
  }
}

function main(): void {
  for (const id of readdirSync(INPUT_DIR).sort()) {
    const puzzle = parsePuzzle(
      readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'),
    );
    const solver = new Solver(puzzle);
    const { grid, solved } = solver.solve();
    let unk = 0;
    if (!solved) {
      for (let i = 0; i < grid.length; i++) if (grid[i] !== FILLED && grid[i] !== EMPTY) unk++;
    }
    console.error(
      `${id}: solved=${solved} nodes=${solver.totalNodes} work=${solver.totalWork} aborted=${solver.aborted} unkLeft=${unk} maxDepth=${solver.maxDepth}`,
    );
    const lines: string[] = [];
    for (let r = 0; r < puzzle.height; r++) {
      let row = '';
      for (let c = 0; c < puzzle.width; c++) {
        row += grid[r * puzzle.width + c] === FILLED ? '#' : '.';
      }
      lines.push(row);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), lines.join('\n') + '\n');
  }
}

main();
