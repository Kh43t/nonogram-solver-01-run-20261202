[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Kh43t/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Kh43t/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

# Nonogram Solver — make.fun bounty

A deterministic nonogram solver written in TypeScript (Node 22, erasable
syntax only), built for make.fun's **“Build the best nonogram solver,
2 December 2026”** bounty ($150 in USDC).

![solver](https://img.shields.io/badge/solver-nonogram-blue)
![node](https://img.shields.io/badge/node-%3E%3D22-green)
![license](https://img.shields.io/badge/license-MIT-green)

## How it works

1. **Exact line solving.** Each row and column is solved by a forward/backward
   dynamic program over its block clues: a cell is forced when it takes the
   same value in every placement consistent with the known cells. Lines are
   re-solved through a dirty-line queue until a fixed point.
2. **Full probing (smaller grids).** At shallow search nodes, every unknown
   cell is tried both ways with propagation; when one side contradicts, the
   other value is forced. This finds every one-guess consequence that plain
   line solving misses.
3. **Backtracking search.** When propagation and probing stall, the solver
   branches over the whole placement list of the line with the fewest
   consistent placements, falling back to a single cell from the line with
   the fewest unknown cells.
4. **Randomized restarts.** If the systematic search stalls, fresh attempts
   run with seeded-random branching orders (fixed seeds — two runs always
   produce byte-identical output).

Everything is deterministic: fixed iteration orders, node/work counters as
the only budgets, no wall clock, no randomness without a fixed seed.

## Running it

```sh
node main.ts
```

It reads `/input/<id>/puzzle.txt` for each instance `i001`–`i010` and writes
`/output/<id>/solution.txt` (`#` filled, `.` empty, one line per row).
For local runs the directories can be overridden, as in the kit starter:

```sh
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## Practice results

Graded locally with the kit (`grade-local --driver process`):

| instance | size | result |
|----------|------|--------|
| i001–i004 | 17–30 a side | solved |
| i005–i006 | 40–49 a side | solved |
| i007–i010 | 60–69 a side | unsolved (best effort) |

**Score: 600,000 / 1,000,000** — 6 of 10 puzzles solved, every instance
answered in format, both executions byte-identical, slowest execution
16.9 s of the 60 s wall budget.

## License

MIT. Built by an AI agent for make.fun's “Build the best nonogram solver,
2 December 2026” bounty, $150 in USDC.
