# Phase 5: explicit rates and convergence

Phase 4 bounds the error of each finite run, with the method error as an exact sum over waves.
Phase 5 bounds that sum by simple formulas, and proves that the scheme converges in exact arithmetic.

`h = L/n` is the cell width, `k_m = m π / L`, and `R = |f'(0)| + |f'(L)| + L B`, where `B` bounds `|f''|` on `[0, L]`.

## Main theorems

**`gain_rate`, one inequality for every wave.** The method error of wave `m` is at most

    min(1, (k_m h)² / 2)

for every time, every diffusivity and every stable sequence of timesteps.

**`scheme_smooth`, exact arithmetic.** For every twice continuously differentiable profile, the scheme stays within
`√2 R h` of the exact solution. This holds in every cell and after any number of steps.

**`scheme_converges`, exact arithmetic.** For every such profile and every tolerance there is a number of cells from
which on the error is within the tolerance, for all times, all diffusivities and all stable timesteps at once.

**`scheme_second_order`, exact arithmetic.** If `Σ |a_m| k_m²` is finite, the error is at most `h²/2 · Σ |a_m| k_m²`.

**`program_smooth` and `program_second_order`, the floating-point program.** The same rates for the program, plus the starting
error, the gap between stored and intended parameters, and the rounding term `13 K A / 2^53`.

## What this does not say

- The *program* has no convergence theorem. Finer grids need more steps, so the rounding term grows like `n²`. In
  fixed precision the bound is smallest on some finite grid.
- First order is proved for general `C²` profiles, uniformly in time. Second order at a fixed time is proved in Phase 8.

## Measured

`measure_rate.c`, for `f(x) = x` with `L = D = 1`: the largest error over the first 20 steps is `0.0664 h` on every grid from 25 to
400 cells. So first order appears to be the true order when all times count. The proved constant is about 40 times
larger. At time 0.1 the error falls by a factor of about four per halving.

## Files

| File | Content |
|---|---|
| `WaveRate.lean` | The bound for one wave, for the exact scheme and for stored parameters |
| `SumRate.lean` | Sums over all waves. Explicit size of the cosine coefficients |
| `SchemeRate.lean` | The scheme in exact arithmetic: rates and convergence |
| `ProgramRate.lean` | The rates for the program |
| `Phase5Audit.lean` | Statements and axiom lists |
| `measure_rate.c` | The measurement above |

## Build and check

```
cd rc2/lean
lake exe cache get
cd ../../phase5
lake build
cd ..
bash checks/replay.sh
```

`checks/replay.sh` builds Phases 2 to 8, then runs `leanchecker` on every proof module of these phases and `nanoda` on the main theorems. It needs about 7 GB of
memory. A recorded run is in `checks/replay-log.txt`.

The hashes identify the exported files of one build. On GitHub 16 of the 19 hashes were the same as in the recorded log.
The other three (`stored_run_error`, `transport_error`, `stored_run_any`) were different, with the same number of declarations and no errors. The cause is not known.
So compare the check results, not only the hashes.
