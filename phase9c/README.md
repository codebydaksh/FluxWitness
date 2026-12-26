# Phase 9c: when is the response of the wave scheme never negative?

Take the standard leapfrog scheme for the wave equation on an infinite grid with any number of directions. Push one point once, and let the
scheme run. Can a later value be negative? This folder gives the complete answer, proved in Lean.

    P₀ = 1 at the origin, 0 elsewhere        P₋₁ = 0
    P(k+1)(x) = 2 (1 - Σ aᵢ) P(k)(x) + Σ aᵢ (P(k)(x + eᵢ) + P(k)(x - eᵢ)) - P(k-1)(x)

The grid is infinite, with a finite number of directions. The weights are `aᵢ = (cᵢ dt / hᵢ)² ≥ 0`, the same for the whole run. `Σ aᵢ ≤ 1` is the **CFL range**, and
`Σ aᵢ = 1` is the **largest timestep**. A direction is **active** if its weight is positive.

In the CFL range no wave grows faster than the number of steps. The constant always grows like that, and at `Σ aᵢ = 1` the checkerboard wave does too. This folder is about
the sign of the response only. Sign, stability and convergence are different questions.

## The theorem

**`nonneg_iff`.** Let all `aᵢ ≥ 0` and `Σ aᵢ ≤ 1`. Then `P(k)(x) ≥ 0` for all `k ≥ 0` and all `x` **exactly when**

- at most one direction is active, or
- exactly two directions are active and `Σ aᵢ = 1`.

**`eventually_nonneg_iff`.** The same holds if only the times after some start are looked at. So in every other case (`bad_negative`)

    for every K there are k ≥ K and x with P(k)(x) < 0.

The point `x` may depend on `k`. The theorem does not say that one point is negative again and again.

| Active directions | Below the largest timestep | At the largest timestep |
|---|---|---|
| 0 or 1 | never negative | never negative |
| 2 | **negative again and again** | never negative |
| 3 or more | **negative again and again** | **negative again and again** |

**`negative_infinitely_often`** is the main step. It needs only `i ≠ j`, `aᵢ > 0`, `aⱼ > 0` and `aᵢ + aⱼ < 1`. Nothing is assumed about the other weights: added up along all other
directions, the values are those of the plane with the two weights `aᵢ`, `aⱼ`, and a negative sum has a negative term.
**`plane_iff`** is the plane with two positive weights.

## The idea of the proof

Suppose that all values are at least 0 from some time on. The proof adds them up with weights that are at least 0, and finds a negative total.

1. In the variables of two directions the values become Chebyshev polynomials of `1 - a - b + a cos x + b cos y`. All other directions drop out
   (`total_cos`).
2. Three frequencies are special: `A`, `B`, `C` with `cos A = 1 - 2a`, `cos B = 1 - 2b`, `cos C = 1 - 2a - 2b`. The weight at time `n` and at a point with
   signs `s = ±1`, `t = ±1` (even or odd position in the two directions) is

       (1 - s sin nA) (1 - t sin nB) (1 + s t cos nC)

   times a factor that keeps the sum near the origin (`near_nonneg`).
3. Add up over time with a factor `rⁿ`, and let `r` go to 1. Every sum has a closed form with one pole (`sums_close`).
4. The four main terms grow like `log 1/(1-r)`, in the ratio `1`, `-1/2`, `-1/2`, `-1/2`. The total goes to minus infinity (`core_integral`). All other
   terms stay bounded, because the three frequencies never resonate when `a + b < 1` (`no_resonance`).

The numbers in step 4 are the true sizes. Lean proves less, and it is enough. With `L = log 1/(1-r)` and one common positive factor:

| Step | What is finite or bounded | Lean |
|---|---|---|
| Values against waves | finite sums, since `P(k)` is 0 outside a box of size `k` | `total_wave`, `total_cos` |
| The factor near the origin | the cosine transform of a triangle on `[0, ε]`, at least 0 | `triangle`, `near_eq` |
| The weighted sum is at least 0 at each time | finite sum | `near_nonneg` |
| Sums over time | the first `N` steps, within 1 of the closed form for all points at once | `sums_close` |
| No resonance | `cos(A ± B) - cos C = 4ab ∓ 4√(ab(1-a)(1-b))`, never 0 | `no_resonance`, `gaps`, `off` |
| Lowest and highest frequency together | at most `5/18 L` + constant | `cone` |
| Each middle frequency | at least `3/16 L` - constant | `saddle` |
| Total | at most constant - `7/72 L`, since `5/18 - 2 · 3/16 = -7/72` | `core_integral` |
| Contradiction | the times before `K` add at most a constant that does not depend on `r`, so the total is bounded below. For `r` close to 1 it is not | `negative_infinitely_often` |

The integrals are over a small square and have one variable at a time, with `arctan` and `log`. No stationary phase is used.

Another proof on paper, by asymptotics for each time, was suggested in an outside review of Phase 9b. It gives more: one of the four points `(0,0)`, `(1,0)`,
`(0,1)`, `(1,1)` is negative infinitely often. Its formula was checked here by numbers, and its algebra by computer. It is not formalized, and the
theorem of this folder does not say where the negative values are.

## What was known

- **One direction:** Ekhad and Zeilberger 1993, Koepf and Schmersau 1997, Grinshpan 2007. See [Phase 9](../phase9/README.md).
- **Two directions, largest timestep:** the values are creation rates of random domino tilings of the Aztec diamond. Cohn, Elkies and Propp 1996,
  Boutillier and others 2017. See [Phase 9b](../phase9b/README.md) and the next section.
- **Another scheme:** Friedrichs and Lewy asked this question in the late 1920s for a different discretization in two dimensions, and Szegő proved the
  positivity in 1933. Their function is `1/((1-x)(1-y) + (1-x)(1-z) + (1-y)(1-z))`. [Scott and Sokal](https://arxiv.org/abs/1301.2449) 2014 settle a related function of four variables. Their results are about other
  polynomials, and we did not find the scheme of this folder there.
- **The negative cases:** we found no earlier statement, and no earlier statement of the classification. The search covered finite differences and
  electromagnetics (discrete Green's functions), domino tilings, Chebyshev expansions, positivity of rational functions, and decay of lattice waves. A thesis with the
  closed forms of electromagnetics (Vazquez, Queen Mary, London) has no statement about signs
  in the text we could read; its formulas were damaged in our copy. Several papers behind paywalls were not read. The tools for a proof on paper are standard, so an expert may consider the result easy or know it. It has not been reviewed by one.

## What `creation_rate` says

Let `λ > 0`, `a = 1/(1+λ)`, `b = λ/(1+λ)`, `n = p + q` and `0 ≤ j ≤ n`. At the point `(x, y) = (q - j, j - p)`, after `n` steps,

    P(n)(x, y) = (λ/(1+λ))ⁿ · c(A, B) · c(B, A)        A = p = (n - x - y)/2        B = n - j = (n + x - y)/2

where `c(A, B)` is the coefficient of `z^A` in `(1 - z)^B (1 + z/λ)^(n-B)`. This is Proposition 21 of Boutillier and others, with the same axes, for
`Cr(x, y, n+1)`: our step `n` is their size `n + 1`. In the generating function this is the extra factor `t`. The formula in
Proposition 23 of Cohn, Elkies and Propp, for `Cr_p(l, m; n+1)`, is the same with `p = λ/(1+λ)`, `x = -m` and `y = -l`.

The points `(q - j, j - p)` are those with `|x| + |y| ≤ n` and `x + y + n` even. At the largest timestep all other values are 0.
**The theorem is an equation between two formulas.** That the right side is the probability of an event in a random tiling is a theorem of the papers, not of this folder.

## Limits

- The infinite grid only. Fixed walls reflect a push upside down, so negative values can appear there in the good cases too.
- One unit push with nothing before it. Other starting data, changing timesteps and rounding are not covered.
- Fixed weights in the CFL range.
- A negative value does not mean that the scheme is unstable or inaccurate. It means that errors cannot be bounded by adding up a response that is never negative.
- No statement about when the first negative value comes, or how large it is. `phase9b/FrontValues.lean` and `phase9b/Dimension.lean` give explicit places close to the
  largest timestep.

## Checks

`check_classification.py` runs the scheme in exact whole numbers. All 19 choices of weights agree with the theorem. In every bad case that was tried, each step after the
first few had a negative value. The Lean theorem says less: infinitely many. The script also tests support, sum, parity, axes and sums along a direction. Finite tests can only find mistakes.

| Weights | First negative value | Negative at |
|---|---|---|
| 1/4, 1/4 | step 3 | 58 of the first 61 times |
| 1/100, 2/100 | step 15 | 46 of 61 |
| 1/101, 99/101 | step 13 | 48 of 61 |
| 1/101, 100/101 | none | 0 of 61 |
| 1/3, 1/3, 1/3 | step 2 | 23 of 25 |
| 1/10, 1/10, 1/10 | step 4 | 21 of 25 |

`measure_certified.py` measures the run of `stored_membrane_run` from the numbers in the proof file. The errors come from a Python copy of the program. The compiled
Lean program gives the same 1024 bit patterns at the 26 steps where it is run.

| | Largest error over steps 0 to 1000 | At step 1000 |
|---|---|---|
| Measured | 4.975e-15, at step 931 | 2.331e-15 |
| Proved | 2.1e-9 | 2.1e-9 |

The scheme is exact for this wave, so this is rounding only. The proof is about Lean's `Float` model; compiler and processor are trusted.
**`run_size`** shows, for every number of steps, that the program returns exactly 1024 numbers, so the theorem does not read a missing one.

Kernel checks of this folder, in GitHub Actions: 14 axiom lists, checked by name. `leanchecker` replays all 10 proof files with Lean's own kernel. `nanoda`, a separate kernel, checks
six theorems with everything they use: `negative_infinitely_often`, `nonneg_iff`, `eventually_nonneg_iff`, `plane_iff`, `creation_rate`, `run_size`.

## Files

| File | Content |
|---|---|
| `Transform.lean` | The response against waves, in any dimension |
| `TimeSum.lean` | Sums over time |
| `Square.lean` | Integrals over a small square |
| `Cone.lean`, `Saddle.lean` | The two estimates with a logarithm |
| `Weights.lean` | The weight that is never negative |
| `Negative.lean` | Negative values at infinitely many times |
| `Classification.lean` | The complete answer |
| `AztecDiamond.lean` | The link to domino tilings |
| `RunSize.lean` | The size of the certified run |
| `Phase9cAudit.lean` | Statements and axiom lists |

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase9c
lake build
python check_classification.py
cd ../phase9b
lake build runmembrane
cd ../phase9c
python measure_certified.py
```
