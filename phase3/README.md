# Phase 3, step 1: rounding error on any grid

Phase 2 proved one run on one grid. These theorems cover the same method for any number of cells, any
diffusivity, any stable sequence of timesteps and, for the rounding part, any starting data.

## Results

**One step** (`heun_rounding`, `heun_float`). If the data has size at most `M`, one Heun step of the
program differs from one exact step by at most `12 M / 2^53`. The constant does not depend on the grid.

**Many steps** (`run_rounding_simple`). For starting data of size at most `A` and up to `10^13` steps,
the program returns finite values, and after `K` steps its rounding error is at most

    13 K A / 2^53

compared with the same scheme in exact arithmetic from the same stored numbers.

**Total error** (`general_error`). For a starting profile `a cos(k y) + b`, with `k` the first wave
number of the interval, the distance to the exact solution is at most

    starting error  +  method error of order h² and dt²  +  13 K A / 2^53

with the method error written out in the statement.

**The Phase 2 run again** (`stored_run_from_general`). The 400-cell result with 7.05 × 10⁻⁹ follows
from the general theorem. So its conditions can be met, and no accuracy was lost.

## Conditions

| Condition | Where |
|---|---|
| Stored diffusivity, squared spacing and timesteps are finite. None is above `2^200`. The squared spacing is at least `2^-200` | `Params`, `Step` |
| Timesteps are not negative and meet the stability limit `2 d dt ≤ dx²`, in the stored values | `Step` |
| Starting values are finite, with a bound `A` between `2^-100` and `2^99` | theorem statement |

## Why it works

The exact scheme replaces each value by an average of its neighbours, so it never enlarges the data
or a difference between two runs. Errors therefore add up and do not grow. The stability limit also
bounds the factor `d dt / dx²` by one half, which cancels the large quotient by a small `dx²`.

## Files

| File | Content |
|---|---|
| `GeneralSolver.lean` | The solver with the diffusivity as an argument. Needs only Lean |
| `WideBridge.lean` | The Phase 2 operation bridge, with the size limit raised to `2^900` |
| `EulerRounding.lean`, `StepRounding.lean` | Rounding error of one stage and one step |
| `GeneralRun.lean` | The program follows the rounded scheme. Error over `K` steps |
| `GeneralBound.lean` | Total error against the exact solution |
| `Benchmark400.lean` | The Phase 2 run as a special case |
| `RunGrid.lean`, `measure_rounding.py` | Measurements on other grids |
| `Phase3Audit.lean` | Statements and axiom lists |

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase3
lake build
lake build rungrid
python measure_rounding.py
```

## Proved, measured, trusted

- **Proved:** the theorems above, about Lean's logical model of `Float`.
- **Measured:** nine runs with random data and uneven timesteps, 1 to 2000 cells. The bound held in all.
  For a single step the measured error reached 14% of the bound. Over many steps it was hundreds to
  over ten thousand times smaller, because real rounding errors largely cancel and the proof does not use that.
- **Trusted:** as in Phase 2, the Lean kernel, and the compiler and processor when the program runs.

## Not covered yet

- Starting profiles that are sums of cosine waves. `general_error` has one wave, the first of the interval.
- `general_error` uses the diffusivity the scheme sees, `d h² / dx²` with the stored `dx²`, and the sum of
  the stored timesteps. Replacing them by the intended values adds a small term, done so far only for
  the 400-cell run.
