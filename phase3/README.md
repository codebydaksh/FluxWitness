# Phase 3: a theorem about the method

Phase 2 proved one run on one grid. The theorems here cover the same method for any number of cells,
any diffusivity, any stable sequence of timesteps, and any starting profile that is a finite sum of
cosine waves. For the rounding part, any starting data is allowed.

## Main theorem

`waves_error`. Let the exact solution be

    u(x, t) = Σ a_m exp(-D k_m² t) cos(k_m x),   k_m = m π / L,

for a finite set of whole numbers `m` (wave 0 is a constant). After `K` steps, every cell of the
program's output is finite and its distance to `u` at the intended time `T` is at most the sum of

1. **starting values:** their distance to the profile,
2. **method:** `Σ |a_m| · rate(k_m) · time`, where the rate is of order h² and dt²,
3. **parameters:** `Σ |a_m| k_m² · |D' T' - D T|`, the gap between stored and intended diffusivity and time,
4. **rounding:** `13 K A / 2^53`, where `A` bounds the starting data.

Rounding is counted once, however many waves there are. `waveSolution_heat`, `waveSolution_initial` and
`waveSolution_boundary` prove that `u` solves the heat equation, starts from the profile, and has zero
slope at both ends.

## Results with no hypotheses

| Theorem | Starting profile on 400 cells | Proved error at time 1 | Measured |
|---|---|---|---|
| `stored_run_from_waves` | `1 + (1/2) cos θ`, the Phase 2 run | 7.05 × 10⁻⁹ | 7.03 × 10⁻⁹ |
| `fourTerm_run_error` | `1 + (1/2) cos θ + (1/4) cos 2θ + (1/8) cos 3θ` | 2.1 × 10⁻⁷ | 2.02 × 10⁻⁷ |

`run400` gives the bound for any other finite sum on that grid, as a formula in the coefficients.

## Rounding alone

- `heun_rounding`, `heun_float`: for data of size `M`, one step has rounding error at most `12 M / 2^53`.
  The constant does not depend on the grid.
- `run_rounding_simple`: for any starting data of size `A` and up to `10^13` steps, the program stays
  within `13 K A / 2^53` of the same scheme in exact arithmetic.

## Conditions

| Condition | Where |
|---|---|
| Stored diffusivity, squared spacing and timesteps are finite. None is above `2^200`. The squared spacing is at least `2^-200` | `Params`, `Step` |
| Timesteps are not negative and meet the stability limit `2 d dt ≤ dx²`, in the stored values | `Step` |
| At most `10^13` steps | theorem statement |
| Starting values are finite, with a bound `A` between `2^-100` and `2^99` | theorem statement |

## Why it works

The exact scheme replaces each value by an average of its neighbours, so it never enlarges the data
or a difference between two runs. Errors therefore add up and do not grow. The stability limit also
bounds the factor `d dt / dx²` by one half, which cancels the large quotient by a small `dx²`.
The exact scheme is linear, so the method errors of the waves add.

## Files

| File | Content |
|---|---|
| `GeneralSolver.lean` | The solver with the diffusivity as an argument. Needs only Lean |
| `WideBridge.lean` | The Phase 2 operation bridge, with the size limit raised to `2^900` |
| `EulerRounding.lean`, `StepRounding.lean` | Rounding error of one stage and one step |
| `GeneralRun.lean` | The program follows the rounded scheme. Error over `K` steps |
| `GeneralBound.lean`, `Benchmark400.lean` | Step 1: one wave on any grid, and the Phase 2 run from it |
| `WaveSolution.lean` | The exact solution for a sum of waves |
| `Waves.lean` | Method error of the exact scheme for a sum of waves |
| `WavesBound.lean` | The main theorem |
| `BenchmarkWaves.lean`, `FourTermRun.lean` | The two concrete runs in the table |
| `RunGrid.lean`, `measure_rounding.py` | Measured rounding error on other grids |
| `RunGiven.lean`, `measure_waves.py` | Measured total error for sums of waves |
| `Phase3Audit.lean` | Statements and axiom lists |

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase3
lake build
lake build rungrid rungiven
python measure_rounding.py
python measure_waves.py
```

## Proved, measured, trusted

- **Proved:** the theorems above, about Lean's logical model of `Float`.
- **Measured:** the bounds held in every run.
  - Rounding: for a single step the error reached 14% of the bound. Over many steps it was hundreds to
    over ten thousand times smaller, because real rounding errors largely cancel and the proof does not use that.
  - Total error: close to the bound for a few low waves (98% for the four-term run). For many high waves the
    bound is far too large, in one test more than a thousand times. It grows like `m⁴` and does not use the
    fast decay of high waves.
- **Trusted:** as in Phase 2, the Lean kernel, and the compiler and processor when the program runs.

## Not covered

- A useful bound for high waves, which needs their decay in the method error.
- Infinite sums, so a general smooth starting profile. Other boundary conditions. Two dimensions.
