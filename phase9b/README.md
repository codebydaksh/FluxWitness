# Phase 9b: the wave equation in two dimensions

A solver for a vibrating sheet, `u_tt = c₁² u_xx + c₂² u_yy`, on a periodic grid, at the largest stable timestep.

    def membraneCell (r q p w e s n : Float) : Float := r * (w + e) + q * (s + n) - p

`w e s n` are the four neighbours now, `p` is the same point one step earlier. `r` and `q` are the stored values of
`a = (c₁ dt / h₁)²` and `b = (c₂ dt / h₂)²`. The scheme is stable for `a + b ≤ 1`, and the largest stable timestep is `a + b = 1`.

## When is the response to one push never negative?

Push one point of an infinite grid once, and let the scheme run. Can a later value be negative?

| | |
|---|---|
| At the largest timestep, `a + b = 1` | **Never**, for every ratio `a : b`. `planePush_nonneg` |
| Just below it | **Yes, for every ratio** `a : b`. `planePush_negative_near`, `planePush_negative_ratio` |
| Three or more dimensions, at the largest timestep | **Yes, for every ratio** of the directions. `gridPush_negative` |

So two dimensions are the borderline. In one dimension the answer is "never" for every stable timestep, and that was known before ([Phase 9](../phase9/README.md) lists the earlier proofs).

**`planePush_square`** gives the values at `a + b = 1`. After `k = p + q` steps, the value at the point `(q - j, j - p)` is

    j! (k - j)! / (p! q!) · R²

where `R` is one entry of a rotation matrix acting on polynomials of degree `k`. It is a single square times a positive number.
After one step, for example, the four neighbours hold `a`, `a`, `b`, `b`. After two steps the starting point holds `(a - b)²`.

**`planePush_layers`** gives the three outermost layers of values for every `a` and `b`. The third one is negative exactly when

    a²/p + b²/q + 2 (1 - a - b)² < 1/(p + q)

for its position `(p - 1, q - 1)`. If `a : b = p : q`, this holds for all `0 < 1 - a - b < 2 / (2(p+q) + 1)`.

**`gridPush_layers`** is the same in `d` dimensions, for weights `a₁ … a_d`. At the largest timestep, `a₁ + … + a_d = 1`, the third layer is negative exactly when

    a₁²/p₁ + … + a_d²/p_d < 1/(p₁ + … + p_d - d + 2)

The left side is at least `1/(p₁ + … + p_d)`, with equality when the weights are in the ratio of the `p`. So `d = 2` is the case where the two sides can only
be equal, and from `d = 3` on the inequality can be met. In three dimensions the wave equation itself, in free space, answers a push
(a starting velocity at one point) with a measure that is never negative. The scheme does not.

**`line_from_plane`**: adding up the two-dimensional values along one direction gives the one-dimensional values, for every timestep. So the known
one-dimensional fact follows from the two-dimensional one.

### Why it matters

If no response is negative, the response to a push adds up to `k + 1` after `k` steps, also in absolute value. This bounds the **largest error over all
points**. The usual energy argument bounds an average, and in two dimensions the step from an average to the largest value costs accuracy.

### Is it new?

**The positive half is not new.** An earlier version of this file said that we had found no earlier statement. That was wrong.

- At `a + b = 1` the values are the **creation rates of random domino tilings of the Aztec diamond**, which are probabilities.
  [Cohn, Elkies and Propp](https://arxiv.org/abs/math/0008243) (1996) give the formula, for equal weights in Proposition 2 and for all weights in Proposition 23.
  For equal weights they also write it as a positive number times a square, by the same factorial identity as here, and conclude that it is not negative.
  They credit W. Jockusch with the remark that these numbers are a numerical approximation of the wave equation.
- [Boutillier, Bouttier, Chapuy, Corteel and Ramassamy](https://arxiv.org/abs/1504.05176) (2017) give the generating function, equation (99). With
  `a = 1/(1+λ)` and `b = λ/(1+λ)` it is the one of this scheme.
- [Chelkak and Ramassamy](https://cml.centre-mersenne.org/item/10.5802/cml.94.pdf) (2021) state the discrete wave equation itself, for equal weights.
- `creation_rate` in [Phase 9c](../phase9c/README.md) proves that both formulas agree.

**The question is old.** Friedrichs and Lewy asked it in the late 1920s for another discretization of the wave equation in two dimensions. Szegő proved the
positivity they needed in 1933. [Scott and Sokal](https://arxiv.org/abs/1301.2449) (2014) tell this story and prove much more.

**The negative half.** We found no earlier statement that positivity fails just below the largest timestep, or in three and more dimensions. Closed forms for the
response are known in electromagnetics, for example [Jeng 2011](https://ieeexplore.ieee.org/document/5704557/), of which we could read only the abstract.
[Phase 9c](../phase9c/README.md) completes this half. If you know an earlier source, please open an issue.

## Total error of the program

**`membrane_error`.** Let `U` be a periodic solution of the equation with bounded fourth derivatives. Let the stored `r` and `q` be at least 0 and add up to exactly 1.
After `k ≤ K` steps, with `K ≤ 2²⁴`, every value of the program is finite and within

    E + 18 K (K+1) (A + E) / 2⁵³

of `U`, at every point of the grid. `A` bounds the solution. `E` contains the starting errors, the gap between stored and intended parameters, and
the method error, which is second order. The number 18 is computed from the program by the calculator of Phase 7.

**`stored_membrane_run`** has no conditions. 1024 starting values of `cos 2πx cos 2πy` are written in the file as bits. For **every** number of
steps up to 1000, all 1024 numbers are finite and within `2.1 × 10⁻⁹` of the exact wave. For this wave and this timestep the scheme itself is exact, so
this result tests the rounding part only.

**`standing_wave`** shows that the conditions of `membrane_error` can be met.

**`leapfrog_error`** is the theorem behind both this program and the string: it holds for any scheme `u(k+2) = S u(k+1) - u(k)` whose responses add up to at
most `k + 1` in absolute value.

## A sharper bound for the string

The bound of Phase 9 adds the errors made in space and in time. In the scheme they partly cancel.

**`wave_error_sharp`** keeps this, for the same program and the same conditions. With `s = c dt`, the method error of one step is at most
`s² |h² - s²| (F4 + G4) / 12`, plus the gap between the stored parameter and `s²/h²`. It is zero at the largest timestep
(`sharpStep_limit`). Only the first step keeps an error there, `h³ G3 / 6`, and only if the string starts with a velocity (`sharpStart_limit`).

## The statement in the earlier Coq work

**`boldo_lemma_two`** states the missing fact with the definition used by
[Boldo and others](https://arxiv.org/abs/1112.1795), for their sequence, and proves it. Their Coq files are not touched, and their C program is not checked here.

## Measured against proved

| Sheet | Cells | Steps | Measured | Bound | Ratio |
|---|---|---|---|---|---|
| One wave along x | 32 × 32 | 32 | 3.427e-03 | 4.756e-02 | 7.2% |
| One wave along x | 64 × 64 | 64 | 8.591e-04 | 1.189e-02 | 7.2% |
| One wave along x | 128 × 128 | 128 | 2.149e-04 | 2.973e-03 | 7.2% |
| Three waves | 64 × 64 | 64 | 6.185e-03 | 3.904e-01 | 1.6% |
| Three waves | 128 × 128 | 128 | 1.555e-03 | 9.760e-02 | 1.6% |
| Different speeds, `r = 1/4` | 48 × 64 | 64 | 7.895e-03 | 1.723e-01 | 4.6% |
| Wave along the diagonal | 32 × 32 | 1000 | 2.554e-15 | 1.239e+02 | below 0.1% |

The diagonal wave here starts from the exact values rounded once. The proof file rounds them in another way: 720 of its 1024 starting values differ
in the last bits. `phase9c/measure_certified.py` measures the certified values themselves.

| String | Cells | Steps | `c dt / h` | Measured | Phase 9 bound | New bound |
|---|---|---|---|---|---|---|
| One sine | 200 | 200 | 0.5 | 1.211e-05 | 3.171e-05 | 1.903e-05 |
| One sine | 200 | 200 | 0.8 | 5.468e-06 | 1.065e-04 | 2.338e-05 |
| One sine | 200 | 200 | 0.99 | 1.999e-08 | 1.969e-04 | 1.979e-06 |
| One sine | 200 | 200 | 1 | 9.330e-16 | 2.029e-04 | 1.116e-10 |
| Three sines, long run | 100 | 30000 | 1 | 1.238e-15 | 2137 | 4.372e-06 |
| Push only, one step | 10 | 1 | 1 | 1.637e-03 | 1.903e-03 | 1.645e-03 |
| One sine, long run | 200 | 20000 | 0.8 | 4.326e-07 | 1.065 | 0.2338 |

`check_positivity.py` compares both closed forms with the scheme itself in exact fractions: 7791 and 220 values, all equal. It also looks for the first
negative value below the largest timestep. It found one in every case it tried, down to `a + b = 1/5`. That is a test, not a proof:
the theorems of this folder cover the region close to `a + b = 1`, and equal `a = b` between 3/10 and 1/2. [Phase 9c](../phase9c/README.md)
proves it for every `a + b < 1`.

## Limits

- The two-dimensional error theorem needs `r + q = 1` exactly in the stored numbers, for example 1/2 and 1/2, or 1/4 and 3/4.
- Constant speeds, a periodic grid, no walls, no damping.
- The solution is assumed to exist and to be smooth. In two dimensions, existence is shown here only for one family of standing waves, and
  uniqueness is not shown.
- The bounds grow like the square of the time. The last rows of both tables show how weak they are in long runs with a method error, and the diagonal wave shows it too.
- A negative response does not mean that the scheme is unstable. It means that this way of bounding the largest error stops working.
- The conditions of the earlier phases on Lean's `Float` model, the compiler and the processor still apply.

## Files

| File | Content |
|---|---|
| `TwoAngles.lean` | The algebra behind the squares |
| `Leapfrog.lean` | Stability and total error for any scheme of this kind |
| `PlaneKernel.lean` | The squares, and no negative values at `a + b = 1` |
| `FrontValues.lean` | The three outermost layers, and negative values just below `a + b = 1` |
| `Dimension.lean` | Any number of dimensions |
| `MembraneSolver.lean` | The program |
| `MembraneError.lean` | Rounding, method error, and the main theorem |
| `StandingWave.lean`, `MembraneRun.lean` | A solution that meets the conditions, and the run with no conditions |
| `SharpString.lean` | The sharper bound for the string |
| `EarlierWork.lean` | The statement of the Coq work, and one dimension from two |
| `Phase9bAudit.lean` | Statements and axiom lists |
| `check_positivity.py`, `measure_membrane.py` | The exact checks and the tables above |

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase9b
lake build
lake build runmembrane @fluxwitness_phase9/runwave
python check_positivity.py
python measure_membrane.py
```
