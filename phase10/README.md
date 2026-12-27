# Phase 10: a negative value at every late step

[Phase 9c](../phase9c/README.md) decides for which weights the response of the standard wave scheme to one push is never negative. In every other case it is negative
**at infinitely many steps**. This folder proves more: it is negative **at every step from some step on**.

    P₀ = 1 at the origin, 0 elsewhere        P₋₁ = 0
    P(k+1)(x) = 2 (1 - Σ aᵢ) P(k)(x) + Σ aᵢ (P(k)(x + eᵢ) + P(k)(x - eᵢ)) - P(k-1)(x)

The grid is infinite, with a finite number of directions.

## The theorems

**`negative_every_late`.** Let `i ≠ j`, `aᵢ > 0`, `aⱼ > 0` and `aᵢ + aⱼ < 1`. Then there is a `K` such that

    for every k ≥ K there is an x with P(k)(x) < 0.

Nothing is assumed about the other weights.

**`bad_every_late`.** Let all `aᵢ ≥ 0` and `Σ aᵢ ≤ 1`. The conclusion holds in every case that is not good. *Good* means: at most one direction is active, or exactly
two are and `Σ aᵢ = 1`.

**`often_nonneg_iff`.** So there are only two kinds of weights in this range. Either no value is ever negative, or only finitely many steps are free of negative values.

**`plane_every_late`** is the plane with two positive weights.

## The idea of the proof

Fix a late step `n = k + 1` and suppose that no value is negative at this step. Add the values up with a weight that is never negative. The proof finds a negative total.

1. **Two directions are enough.** Added up along all other directions, the values are those of the plane with weights `a = aᵢ`, `b = aⱼ`.
2. **The weight** is, with `s`, `t` the signs `±1` of the even and odd positions, `q₁ = xᵢ²/(a n)`, `q₂ = xⱼ²/(b n)` and a small `ε > 0`,

       exp(-ε (q₁ + q₂)) · (1 - s h(n A + ½ sin A (q₁ - q₂))) · (1 + s t g(n C + ½ sin C (q₁ + q₂)))

   where `cos A = 1 - 2a`, `cos C = 1 - 2a - 2b`, and `h(u) = (3 sin u - sin³u)/2`, `g(u) = (3 cos u - cos³u)/2`. Both `h` and `g` stay between `-1` and `1`, so the
   weight is never negative (`lens_nonneg`).
3. **Each part is a Gaussian with a complex exponent** (`lens_eq`). A Gaussian is a superposition of waves, and the response against a wave is a Chebyshev polynomial. So each
   part becomes an integral over the frequencies (`gsum_eq`).
4. **The limits for late steps.** The slow waves give `1/(2ε)` (`slow_sum`). The highest frequencies in the first direction, and in both together, follow the weight and
   take away `(9/16)/(2ε)` each (`corner_sum`, `at_first`, `at_both`). The highest frequency in the second direction is of order `1/√ε` (`at_second`).
5. **The total** is `(1 - 9/8)/(2ε)` up to terms of order `1/√ε`. For small `ε` this is negative at every late step.

The number `9/8` decides. A pure wave between `-1` and `1` has first harmonic 1, and the total would be `0 · 1/(2ε)`: no answer. The waves `h` and `g` are a little flatter,
stay between `-1` and `1`, and have first harmonic `9/8 = 3/2 - 3/8`.

The proof of Phase 9c adds up over all steps and finds a logarithm. This one looks at one step at a time and needs no sum over time.

For step 4, near the corner `(0, 0)` the frequencies are written in polar coordinates. Along a ray the response times the radius is almost the derivative of a bounded
oscillation, so one integration by parts gives the limit (`ray_split`, `cone_limit`). At the other corners the response has a bounded limit shape
(`corner_limit`), and a bound that grows like the square of the distance (`corner_bound`) is enough for dominated convergence.

## What it does not say

- No number for `K`. For weights `1/1000, 1/1000` the first negative value comes at step 57.
- Not where the negative values are, or how large they are. The point `x` may depend on the step. Lean proves neither.
- Infinite grid, fixed weights and one unit push, as in Phase 9c. Walls, changing timesteps and rounding are not covered.
- A negative value does not mean that the scheme is unstable or inaccurate.

An earlier argument on paper, by asymptotics for each step, also gives every late step, and more: where a negative value is and how fast it grows. It was suggested in an
outside review of Phase 9b and is not formalized. The proof in this folder is a different one. We found no earlier statement of the result; the search and its gaps are described in
[Phase 9c](../phase9c/README.md#what-was-known). It has not been reviewed by an expert.

## Checks

`check_every_late.py` runs the scheme in exact whole numbers, without rounding. Finite tests can only find mistakes.

| Weights | Steps tried | Steps without a negative value |
|---|---|---|
| 1/4, 1/4 | 160 | 0 to 2 |
| 1/100, 2/100 | 160 | 0 to 14 |
| 1/101, 99/101 | 160 | 0 to 12 |
| 1/1000, 1/1000 | 120 | 0 to 56 |
| 499/1000, 500/1000 | 120 | 0, 1, 3, 5, 7 |
| 1/3, 1/3, 1/3 | 36 | 0, 1 |
| 1/10, 1/10, 1/10 | 36 | 0 to 3 |

`Phase10Audit.lean` lists the statements and the axioms: only `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` replays the five proof files with Lean's own kernel, and
`nanoda`, a separate kernel, checks the four theorems above with everything they use.

## Files

| File | Content |
|---|---|
| `GaussPair.lean` | The response added up against a Gaussian, as an integral over the frequencies |
| `Corner.lean` | The response near the three corners with high frequencies |
| `SlowWaves.lean` | The response near the corner `(0, 0)` |
| `CornerSum.lean` | The limits of the sums at all four corners |
| `EveryLate.lean` | The weight and the theorems |
| `Phase10Audit.lean` | Statements and axiom lists |

## Build

The short test downloads only the Mathlib files that are needed (listed by `checks/needed_mathlib.py`), builds this folder and what it uses, and runs all checks above:

```
bash phase10/fast_check.sh
```

Or by hand, with all of Mathlib:

```
cd rc2/lean
lake exe cache get
cd ../../phase10
lake build
python check_every_late.py
```
