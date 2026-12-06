# Rubik's Cube Solver — 697,000 Practice, 10/10 Solved, 19.6 Moves Average

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/lalangweb3/rubiks-cube-solver-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/lalangweb3/rubiks-cube-solver-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206?utm_source=github&utm_medium=readme&utm_campaign=rubiks-cube-solver-20261206)

Entry for the [make.fun Rubik's Cube solver bounty](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206) — one program answers 10 scrambled 3×3×3 cubes in a single run, as short as possible in the half-turn metric.

## Results (practice set, verified by an independent simulator)

| | |
|---|---|
| Practice score | **697,000 / 1,000,000** |
| Solved | **10 / 10** |
| Average solution | **19.6 moves** (par 14–16, scrambles 16–18) |
| Best single cube | 16 moves (903 pts) |
| Wall time, 10 cubes | ~18.5 s of the 60 s budget |
| Determinism | Two runs byte-identical |

House baseline (make.fun two-phase 1.0.0) scores roughly 610,000–650,000 on the same kind of set, so this entry clears the reward bar.

## How it works

`main.ts` (Node 22, standard library only, no network) implements Kociemba's
two-phase algorithm from first principles:

- Move tables and pruning tables (twist/flip/slice, corner/edge/slice) are
  computed at startup by BFS — fully deterministic, nothing shipped as data.
- Phase 1 searches into the two-phase subgroup with IDA*; phase 2 finishes
  inside it. Six variants are tried per cube (3 axes × normal/inverse) and
  the shortest solution wins.
- The search budget is a pure node counter (12M nodes per cube) — no wall
  clock, no randomness, no environment reads — so two executions produce
  byte-identical answers.

## Usage

```sh
node main.ts            # reads /input/i001..i010/cube.txt, writes /output/<id>/solution.txt
node main.ts --selftest # built-in sanity checks
```

For local testing the input/output roots can be passed as arguments:
`node main.ts <input-dir> <output-dir>`.

## License

MIT — see [LICENSE](LICENSE).
