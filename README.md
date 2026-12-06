# Rubik's Cube solver — make.fun bounty `rubiks-cube-solver-01-run-20261206`

A fast, deterministic two-phase (Kociemba) solver for the 3×3×3 cube, written
from scratch in dependency-free JavaScript (`main.ts`, runs as `node main.ts`).

How it works:

- The cube is held in cubie form (corner/edge permutation + orientation).
- At startup it builds small coordinate move tables (flip, twist, E-slice,
  corner permutation, U/D edge permutation, E-slice permutation) and four
  breadth-first pruning tables: (flip, slice), (twist, slice),
  (corner-perm, slice-perm), (edge-perm, slice-perm).
- The search is a two-phase IDA*: phase 1 reaches the subgroup G1, phase 2
  solves inside G1. Candidate moves are tried in order of increasing
  remaining heuristic. Total length is tried from short to long (anchor at 22
  moves, then shorten one move at a time), so the first solution found for a
  cube is short — typically 18–21 moves on the practice set.
- Every budget is a node count, never the wall clock, so two runs on the same
  set write byte-identical `solution.txt` files. No randomness, no network,
  no clock reads.

Practice set (kit): **663,744 / 1,000,000** — all 10 cubes solved
(18–21 moves), vs 585,405 for the house baseline (two-phase 1.0.0).
Runtime ≈ 14 s for the whole set on this machine, inside the 60 s wall.

## Layout

- `main.ts` — the whole solver (entrypoint the grader runs).
- `package.json` — `{"type": "module"}` so Node treats `main.ts` as ESM.
- `LICENSE` — MIT.
