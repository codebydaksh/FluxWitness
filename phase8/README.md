# Phase 8: the exact solution is unique, and second order at a fixed time

This phase closes two gaps in the heat equation results. The program is the Phase 3 solver, unchanged.

`h = L/n` is the cell width, and `R = |f'(0)| + |f'(L)| + L B`, where `B` bounds `|f''|` on `[0, L]`.

## The exact solution

`HeatSolution D L T f u` says that `u` is a classical solution of `u_t = D u_xx` on `[0, L]` up to time `T`: continuous up to the start
and the ends, starting from `f`, with zero slope at both ends.

- **`heat_unique`**: two classical solutions with the same start are equal. The proof is the maximum principle.
- `heat_exists`: for every twice continuously differentiable `f` the cosine series of Phase 4 is a classical solution.
- `heat_is_series`: so every classical solution is that series.

The theorems below are about **any** classical solution `u`, not about a formula chosen by us.

## Second order

**`scheme_fixed_time`, exact arithmetic.** For every twice continuously differentiable profile, the scheme at time `t > 0` is within

    (2R/L) · (1 + L² / (D t)) · h²

of the exact solution, in every cell and for every stable sequence of timesteps.

**`program_fixed_time`, the floating-point program.** The same, plus the starting error, the gap between stored and intended parameters, and the
rounding term `13 K A / 2^53`.

**`program_all_times`.** The Phase 5 bound of the program, for any classical solution.

**`stored_run_any`, `series_run_any`.** The two stored 400-cell runs of Phases 2 and 4 are within `7.05e-9` and `2.13e-6` of any classical
solution. There is no condition on the program.

## Why it is true

The scheme does not damp every high wave. On the grid, wave `m = q n + r` looks like wave `min(r, n - r)`, so waves close to a multiple of `n` survive.

- `low_gap_time`: a wave with `k h ≤ π/2` has a method error of at most `4/3 · h² / (D t)`, whatever `k` is.
- `gain_decay`, `total_decay`: every wave is damped at least by `exp(-(D t / h²) sin²(k h))`.
- `fixed_time_sum`: the coefficients of a `C²` profile fall like `1/m²`. So the high waves, added in groups of `n`, are of size `h²`.

## Measured

`measure_fixed_time.c`, with `L = D = 1` and the largest stable timestep. The table shows time 0.1.

| Profile | Cells | Error | Falls by | Error / h² | Bound / h² |
|---|---|---|---|---|---|
| `x` | 100 | 6.094e-06 | 4.01 | 0.0609 | 44 |
| `x` | 200 | 1.523e-06 | 4.00 | 0.0609 | 44 |
| `x` | 400 | 3.806e-07 | 4.00 | 0.0609 | 44 |
| `x²` | 100 | 1.264e-05 | 4.02 | 0.1264 | 88 |
| `x²` | 200 | 3.152e-06 | 4.01 | 0.1261 | 88 |
| `x²` | 400 | 7.873e-07 | 4.00 | 0.1260 | 88 |
| `abs(x - 0.3)^2.5` | 100 | 9.667e-06 | 4.02 | 0.0967 | 110 |
| `abs(x - 0.3)^2.5` | 200 | 2.411e-06 | 4.01 | 0.0964 | 110 |
| `abs(x - 0.3)^2.5` | 400 | 6.020e-07 | 4.00 | 0.0963 | 110 |

The last profile has two continuous derivatives, not three. The order is right, and **the constant is far too large**: about 700 to 1,150 times at
time 0.1. For the sharpest bound of a given run use the wave sum of Phase 4.

## Not covered

- The bound grows without limit as `t` goes to 0. For all times at once Phase 5 has first order.
- The constant is not sharp.
- The program has no convergence theorem, because the rounding term grows on finer grids.
- One dimension, constant diffusivity, zero slope at both ends.

## Files

| File | Content |
|---|---|
| `HeatUnique.lean` | Classical solutions: uniqueness and existence |
| `WaveDecay.lean` | How fast the scheme damps each wave |
| `FixedTimeSum.lean` | The sum over all waves |
| `FixedTime.lean` | The theorems for the scheme and the program |
| `BenchmarkUnique.lean` | The two stored 400-cell runs |
| `Phase8Audit.lean` | Statements and axiom lists |
| `measure_fixed_time.c` | The measurement above |

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase8
lake build
```
