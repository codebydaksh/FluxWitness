# Phase 9: the wave equation

A solver for a vibrating string, `u_tt = c² u_xx` with fixed ends, and a proof of its total error in floating point.

    def stringCell (r p u l e : Float) : Float := 2.0 * u - p + r * ((l - u) + (e - u))

`u` is a point now, `p` the same point one step earlier, `l` and `e` its neighbours, and `r` the stored value of `(c dt / h)²`.

## Main theorem

**`wave_error`.** Let `U` be any solution of the wave equation whose starting shape `f` and velocity `g` are odd about both ends, with
bounded fourth and third derivatives. Let `r` be any number from 0 to 1. After `k ≤ K` steps, with `K ≤ 2²⁴`, every value of the program is finite and within

    E + 25 K (K+1) (A + E) / 2⁵³

of `U`, at every point of the string. `A` bounds the solution. `E` contains the starting errors, the gap between stored and intended
parameters, and the method error, which is second order in `h` and `dt`. The timestep is the same for the whole run.

The error is the **largest error over all points**, not an average. The largest stable timestep, `c dt = h`, is included.

## The step that was missing before

Boldo, Clément, Filliâtre, Mayero, Melquiond and Weis verified a C program for this equation in Coq
([2013](https://arxiv.org/abs/1112.1795), [2014](https://arxiv.org/abs/1212.6641)). Their rounding proof needs one fact: if the scheme is
pushed once, at one point, no later value is negative. Their proof of it, found by Kauers and Pillwein, uses Jacobi polynomials and an
inequality of Askey and Gasper. They did not formalise it, and it stayed as an axiom in the Coq development.

**`fundamental_nonneg`** is that fact, proved here in Lean with no added axioms, for every `a = (c dt / h)²` from 0 to 1.

It is a fact about the **infinite line**, before any wave reaches an end. A string with fixed ends does give negative values, because its ends
reflect a push upside down. The program is a string with fixed ends, and its stability is `string_stable`: the string is treated as an odd
periodic wave on the infinite line.

The proof does not use Jacobi polynomials. Write `c² = 1 - a`, `s² = a`.

- `2c² + s² (z + 1/z)` is the trace of a commutator of a rotation and a diagonal 2 × 2 matrix.
- `diag_rec`, `trace_rec`: the traces of its action on polynomials of degree `k` follow the recurrence of the scheme.
- `rot_symm`: the entries of a rotation and of its inverse agree up to positive factors.
- `cheb_weights`: so every value after `k` steps is a sum of squares with positive factors.
- `weights_total`: the values after `k + 1` steps add up to `k + 1`.

**`wave_stable`** follows: if every step adds an error of at most `F`, the error after `K + 1` steps is at most
`(K+1) E1 + K E0 + K (K+1)/2 · F`. The earlier proof used the energy for the method error, and this fact only for rounding. Here one theorem
covers both.

### Earlier proofs of this fact

The fact is not new, and neither is a proof by squares.

- [Ekhad and Zeilberger](https://arxiv.org/abs/math/9307209) (1993) prove the same positivity, with `c = 1 - a`, for their short version of
  Weinstein's proof of the Bieberbach conjecture. Their proof also uses squares.
- Koepf and Schmersau, *Weinstein's functions and the Askey-Gasper identity* (1997), prove it with an addition theorem.
- [Grinshpan](https://www.math.drexel.edu/~tolya/cpfdwe_c.pdf), *A note on Chebyshev polynomials and finite difference wave equation* (2007),
  states it for exactly this scheme, and proves it with an addition theorem.
- Kauers and Pillwein's proof is the one given in the Coq papers above.

What is added here is the machine-checked proof, and its use inside the error theorem of a floating-point program. We found no earlier
machine-checked proof.

## The exact solution

- **`wave_unique`**: two solutions with the same shape and velocity are equal.
- **`wave_exists`**: d'Alembert's formula is a solution.
- `fixed_end`: if the data are odd about a point, the solution is zero there at all times.
- `sine_string`: a sine shape released at rest satisfies the conditions on the data. So the main theorem is not empty.

`WaveSolution` asks for the equation on the whole line and at all times, forward and backward. A string on `[0, L]` is described by odd
continuation of its data about both ends. The continued data must be smooth on the whole line, which asks for more than smoothness on `[0, L]`.

## Measured against proved

| String | Cells | Steps | `c dt / h` | Time | Measured | Bound | Ratio |
|---|---|---|---|---|---|---|---|
| One sine | 50 | 50 | 0.8 | 0.8 | 8.751e-05 | 1.704e-03 | 5.1% |
| One sine | 100 | 100 | 0.8 | 0.8 | 2.187e-05 | 4.260e-04 | 5.1% |
| One sine | 200 | 200 | 0.8 | 0.8 | 5.468e-06 | 1.065e-04 | 5.1% |
| One sine | 400 | 400 | 0.8 | 0.8 | 1.367e-06 | 2.663e-05 | 5.1% |
| Four waves with a push | 100 | 100 | 0.8 | 0.8 | 4.997e-04 | 3.273e-02 | 1.5% |
| Four waves with a push | 400 | 400 | 0.8 | 0.8 | 3.118e-05 | 2.046e-03 | 1.5% |
| 12 random waves | 400 | 1000 | 0.5 | 1.25 | 1.863e-05 | 1.945e-03 | 1.0% |
| 12 random waves | 800 | 1600 | 0.9 | 1.8 | 1.730e-06 | 1.460e-03 | 0.1% |
| One sine, long run | 200 | 20000 | 0.8 | 80 | 4.326e-07 | 1.065 | below 0.1% |
| Largest step | 100 | 1000 | 1 | 10 | 1.128e-15 | 8.117e-02 | below 0.1% |
| Largest step, long run | 100 | 30000 | 1 | 300 | 1.238e-15 | 2137 | below 0.1% |

Both the error and the bound fall by a factor of four when the cells are halved.

**The bound is much weaker than for the heat equation.** It grows like the square of the time, because a push never dies out in a wave. In long
runs it says nothing useful: in the row with 20,000 steps the bound is larger than the wave.

At the largest step, `c dt = h`, every step after the first follows the exact solution. The first step is exact only for a string released at
rest. With a starting velocity it has an error of third order in `h`. The bound above sees none of this.
[Phase 9b](../phase9b/README.md) has a sharper bound that does.

## Files

| File | Content |
|---|---|
| `SquareSum.lean` | The sum of squares |
| `WaveKernel.lean` | No negative values, and stability on the whole line |
| `StringGrid.lean` | The string as a part of the line |
| `WaveExact.lean` | The exact solution |
| `WaveMethod.lean` | Method error of one step |
| `WaveSolver.lean` | The program |
| `WaveError.lean` | Rounding, and the main theorem. The numbers 25 and 15 are computed by the calculator of Phase 7 |
| `StringExample.lean` | A string that satisfies the conditions |
| `Phase9Audit.lean` | Statements and axiom lists |
| `measure_wave.py` | The table above |

## Not covered

- Smooth data only. A plucked string with a corner is not covered.
- One space dimension, constant speed, no damping.
- The conditions of the earlier phases on Lean's `Float` model, the compiler and the processor still apply.

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase9
lake build
lake build runwave
python measure_wave.py
```
