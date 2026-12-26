# Phase 4: any smooth starting profile, with an exact method error

Phase 3 covered finite sums of cosine waves, with a bound that was far too large for high waves.
Phase 4 removes both limits.

## Main theorems

**`smooth_error`.** Let `f` be any twice continuously differentiable starting profile on `[0, L]`. For any
number of cells `n`, any diffusivity and any stable timesteps, every cell of the program's output is
finite after `K` steps. Its distance to the exact solution at time `T` is at most the sum of

1. **starting values:** their distance to `f`,
2. **method:** `Σ |a_m| · |G_m - H_m|` over all waves `m = 0, 1, 2, …`,
3. **rounding:** `13 K A / 2^53`, where `A` bounds the starting data.

Here `a_m` are the cosine coefficients of `f`, `H_m = exp(-D k_m² T)` is the factor of wave `m` in the heat
equation, and `G_m` is its factor in the scheme:

    G_m = Π_j (1 - z_j + z_j²/2),   z_j = 4 (d dt_j / dx²) sin²(m π / (2n))

with the stored `d`, `dt_j` and `dx²`. The gap between stored and intended parameters is inside `G_m - H_m`.

**`series_error`.** The same for a profile given as a cosine series. The only condition is `Σ |a_m| < ∞`.

**`series_run_error`, no hypotheses.** On 400 cells, with the infinite profile

    Σ (1/2)^m cos(m θ) = (4 - 2 cos θ) / (5 - 4 cos θ),   θ = π x / 6,

the program returns 400 finite numbers within 2.13 × 10⁻⁶ of the exact solution at time 1.

## Why high waves are no longer a problem

On this grid every cosine wave is an exact eigenvector of the scheme, including at the reflecting ends
(`wave_second_difference`, `evolve_wave`). So the method error of a wave is known exactly. Both factors lie
between 0 and 1, so no wave contributes more than `|a_m|`.

Waves that the grid cannot resolve are still wrong. Wave `m = 2n` looks constant on the grid, so its factor in the scheme
is 1 while the true factor is close to 0. This aliasing is part of the bound.

`factor_error` gives an explicit size: order `h²` and `dt²`, times at most `1/(D k²) + dt` in place of the
whole time, plus the gap between stored and intended parameters.

## The exact solution

`cosineSeries_heat`, `cosineSeries_initial`, `cosineSeries_continuous` and `cosineSeries_boundary` prove that
the series solves `u_t = D u_xx` for every `t > 0`, starts from the profile, is continuous down to `t = 0`,
and has zero slope at both ends. `cosCoeff_hasSum` proves that the series of a twice continuously
differentiable `f` equals `f` on `[0, L]`. No condition on `f` at the ends is needed.

## Measured against proved

| Run | Cells | Steps | Measured | Phase 4 bound | Phase 3 bound |
|---|---|---|---|---|---|
| Infinite series, stored run | 400 | 223 | 1.801e-06 | 1.802e-06 | 2.116e-06 |
| Four terms, stored run | 400 | 223 | 2.020e-07 | 2.020e-07 | 2.061e-07 |
| Constant and wave 1 | 400 | 223 | 7.027e-09 | 7.028e-09 | 7.047e-09 |
| 3 random waves | 50 | 47 | 2.143e-05 | 2.156e-05 | 3.493e-05 |
| 10 random waves | 100 | 250 | 9.523e-04 | 1.027e-03 | 1.382e+00 |
| 20 random waves | 200 | 56 | 1.341e-02 | 2.456e-02 | 4.353e-01 |
| 5 random waves | 300 | 6120 | 3.049e-05 | 3.067e-05 | 8.221e-03 |
| Triangle profile, 199 waves | 200 | 2000 | 4.578e-06 | 7.181e-06 | 6.539e+01 |

The bound columns are the formulas of the theorems, evaluated in 200-bit arithmetic by
`measure_series.py`. The theorem for the stored infinite series states 2.13 × 10⁻⁶, because its proof
uses the explicit bound of `factor_error` and not the exact factors.

## Files

| File | Content |
|---|---|
| `WaveGain.lean` | Waves are eigenvectors of the scheme. The factor of a wave |
| `GainBounds.lean` | Explicit bounds for the factor |
| `CosineSeries.lean` | The exact solution as an infinite series |
| `SeriesBound.lean` | `series_error` and `factor_error` |
| `SeriesRun.lean` | The run with infinitely many waves |
| `SmoothProfile.lean` | Smooth functions are cosine series. `smooth_error` |
| `Phase4Audit.lean` | Statements and axiom lists |
| `measure_series.py` | The table above |

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase4
lake build
lake build @fluxwitness_phase3/rungiven
python measure_series.py
```

## Not covered

- That the exact solution is the only one. The theorems prove that the series is a solution.
- Other boundary conditions, other equations, two dimensions.
- The conditions of Phase 3 still apply: finite inputs, stable timesteps, at most 10¹³ steps.
- The theorems are about Lean's logical model of `Float`. The compiler and processor are trusted.
