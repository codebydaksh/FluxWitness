# Phase 9c: when is the response of the wave scheme never negative?

Take the standard leapfrog scheme for the wave equation on an infinite grid with any number of directions. Push one point once, and let the
scheme run. Can a later value be negative? This folder gives the complete answer, proved in Lean.

    P₀ = 1 at the origin, 0 elsewhere        P₋₁ = 0
    P(k+1)(x) = 2 (1 - Σ aᵢ) P(k)(x) + Σ aᵢ (P(k)(x + eᵢ) + P(k)(x - eᵢ)) - P(k-1)(x)

The weights are `aᵢ = (cᵢ dt / hᵢ)²`, the same for the whole run. The scheme is stable for `Σ aᵢ ≤ 1`. A direction is **active** if its weight is positive.

## The theorem

**`nonneg_iff`.** Let all `aᵢ ≥ 0` and `Σ aᵢ ≤ 1`. All values are at least 0, at all times and all points, **exactly when**

- at most one direction is active, or
- exactly two directions are active and `Σ aᵢ = 1`, the largest stable timestep.

**`bad_negative`.** In every other case there is a negative value at infinitely many times.

| Active directions | Below the largest timestep | At the largest timestep |
|---|---|---|
| 0 or 1 | never negative | never negative |
| 2 | **negative again and again** | never negative |
| 3 or more | **negative again and again** | **negative again and again** |

**`negative_infinitely_often`** is the main step: if two active directions have weights with `aᵢ + aⱼ < 1`, negative values come back forever, whatever the
other directions do. **`plane_iff`** is the case of the plane, and **`eventually_nonneg_iff`** says that waiting does not help.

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

The sizes in step 4 come from integrals of `arctan` and `log` in one variable (`cone`, `saddle`). No stationary phase is used.

Another proof on paper, by asymptotics for each time, was suggested in an outside review of Phase 9b. It gives more: one of the four points `(0,0)`, `(1,0)`,
`(0,1)`, `(1,1)` is negative infinitely often. Its formula was checked here by numbers, and its algebra by computer. It is not formalized, and the
theorem of this folder does not say where the negative values are.

## What was known

- **One direction:** Ekhad and Zeilberger 1993, Koepf and Schmersau 1997, Grinshpan 2007. See [Phase 9](../phase9/README.md).
- **Two directions, largest timestep:** the values are creation rates of random domino tilings of the Aztec diamond. Cohn, Elkies and Propp 1996,
  Boutillier and others 2017. **`creation_rate`** proves that their formula and the scheme agree. See [Phase 9b](../phase9b/README.md).
- **Another scheme:** Friedrichs and Lewy asked this question in the late 1920s for a different discretization in two dimensions, and Szegő proved the
  positivity in 1933. [Scott and Sokal](https://arxiv.org/abs/1301.2449) 2014 settle a related function of four variables. Their results are about other
  polynomials, and we did not find the scheme of this folder there.
- **The negative cases:** we found no earlier statement, and no earlier statement of the classification. The search covered finite differences and
  electromagnetics (discrete Green's functions), domino tilings, Chebyshev expansions, and positivity of rational functions. Papers behind paywalls were
  not read. The tools for a proof on paper are standard, so an expert may consider the result easy or know it. It has not been reviewed by one.

## Limits

- The infinite grid only. Fixed walls reflect a push upside down, so negative values can appear there in the good cases too.
- Constant weights and stable timesteps.
- A negative value does not mean that the scheme is unstable or inaccurate. It means that errors cannot be bounded by adding up a response that is never negative.
- No statement about when the first negative value comes, or how large it is. `phase9b/FrontValues.lean` and `phase9b/Dimension.lean` give explicit places close to the
  largest timestep.

## Checks

`check_classification.py` runs the scheme in exact fractions. All 18 choices of weights agree with the theorem.

| Weights | First negative value | Negative at |
|---|---|---|
| 1/4, 1/4 | step 3 | 58 of the first 61 times |
| 1/100, 2/100 | step 15 | 46 of 61 |
| 1/101, 99/101 | step 13 | 48 of 61 |
| 1/101, 100/101 | none | 0 of 61 |
| 1/3, 1/3, 1/3 | step 2 | 23 of 25 |
| 1/10, 1/10, 1/10 | step 4 | 21 of 25 |

`measure_certified.py` measures the run of `stored_membrane_run` from the numbers in the proof file. Over all steps from 0 to 1000 the largest error is
`4.975 × 10⁻¹⁵`, at step 931. At step 1000 it is `2.331 × 10⁻¹⁵`. Proved for every step: `2.1 × 10⁻⁹`. **`run_size`** shows that the program returns exactly 1024 numbers, so
the theorem does not read a missing one.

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
