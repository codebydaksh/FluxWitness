# Phase 7: a rounding calculator, and more equations

## The rounding calculator

In earlier phases the rounding error of one step was proved by hand for each formula. Now Lean computes it.

    def burgersCell (c u l : Float) : Float := u - c * u * (u - l)

    #eval constant [⟨1,-1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% burgersCell)   -- some 10

- `formula%` reads the formula from the program. Lean checks by `rfl` that it is the same program.
- Each input gets a range `⟨size, deg, low⟩`: its value is at most `size · M^deg`, where `M` bounds the cell values. For an input that
  is used as a divisor, `low` is a lower bound of its size.
- The result says that one step is within `10 M / 2^53` of the same formula in exact arithmetic, for every `M` between `2⁻¹⁰⁰` and `2¹⁰⁰`.
- **`rounding_bound`** turns the computed number into a theorem. The computation runs in Lean's kernel, with exact fractions.
- **`analyze_sound`** proves once that the calculator is right.

Formulas may use `+`, `-`, `*`, number literals, and division by an input.

This kind of tool is not new. Gappa, VCFloat2 and PRECiSA compute rounding bounds, and newer versions of FloatLib have a `roundoff` tactic for
Lean definitions. This one is small, works on Lean's native `Float` with the pinned version of FloatLib, and gives bounds in the form
the error theorems need.

## Equations

All programs are in `EquationSolvers.lean`. All grids are periodic.

| Theorem | Equation | Notes |
|---|---|---|
| `line_error` | `u_t = D u_xx - a u_x - κ u + F` | `D`, `a`, `κ`, `F` may depend on place and time. `a` may change sign |
| `plane_error` | `u_t = D (u_xx + u_yy)` | Two dimensions, rectangular grid |
| `burgers_error` | `u_t + u u_x = 0` | Nonlinear. While the solution is positive and smooth |

Each theorem bounds the distance between the floating-point output and the exact solution, and shows that every output is finite.
`line_error` covers heat with cooling, transport with diffusion, and variable coefficients.

**The exact solution is an input of these theorems.** They hold for any solution with bounded derivatives. They do not prove that one exists,
or that it is the only one. `wave_solution` gives an explicit solution of the line equation with constant coefficients: a wave that moves,
spreads and cools. For the other cases no solution is constructed in Lean.

For Burgers' equation the bound grows like `exp(B1 t)`, where `B1` bounds the slope. The theorem needs the total bound to stay below
the smallest value of the solution. `near_error` is the general theorem behind it: a step has to be stable only near the exact solution.

## Measured against proved

| Equation | Cells | Steps | Measured | Bound | Ratio |
|---|---|---|---|---|---|
| Heat with cooling | 50 | 63 | 1.266e-03 | 3.327e-03 | 38% |
| Heat with cooling | 100 | 251 | 3.173e-04 | 8.346e-04 | 38% |
| Transport with diffusion | 100 | 157 | 3.346e-02 | 5.937e-02 | 56% |
| Transport with diffusion, moving left | 200 | 563 | 1.827e-02 | 2.747e-02 | 67% |
| Variable coefficients, all three | 50 | 48 | 1.487e-02 | 2.794e-02 | 53% |
| Variable coefficients, all three | 100 | 189 | 6.305e-03 | 1.195e-02 | 53% |
| Heat, two dimensions | 24 × 30 | 18 | 2.527e-03 | 9.380e-03 | 27% |
| Heat, two dimensions | 48 × 60 | 72 | 6.329e-04 | 2.345e-03 | 27% |
| Burgers, smooth | 200 | 42 | 3.089e-03 | 2.229e-02 | 14% |
| Burgers, smooth | 400 | 84 | 1.549e-03 | 1.114e-02 | 14% |
| Burgers, smooth | 800 | 334 | 2.024e-03 | 2.665e-02 | 8% |

Rounding error of one cell in 200,000 random tests, in units of `M / 2^53`:

| Formula | Largest seen | Computed by Lean |
|---|---|---|
| Line | 9.55 | 32 |
| Plane | 7.31 | 22 |
| Burgers | 4.80 | 10 |

## Files

| File | Content |
|---|---|
| `Formula.lean`, `ReadFormula.lean` | The calculator and its proof. Reading a formula from a program |
| `NearCore.lean` | The error theorem for nonlinear steps |
| `Taylor.lean` | Taylor bounds with explicit constants. Periodic neighbours |
| `EquationSolvers.lean` | The three programs |
| `LineEquation.lean`, `Examples.lean` | The line equation, and an explicit solution |
| `PlaneHeat.lean` | Two dimensions |
| `Burgers.lean` | Burgers' equation |
| `Phase7Audit.lean` | Constants, statements and axiom lists |
| `measure_equations.py` | The two tables above |

## Not covered

- Shocks in Burgers' equation, and the wave equation. They need errors measured in another norm.
- The calculator treats inputs as independent. It gives useless bounds for the original heat formula, where a very small
  squared spacing cancels against a very small timestep. Programs should use stored weights, as here.
- First order in time for all three programs, and first order in space for the transport parts.
- The conditions of the earlier phases on Lean's `Float` model, the compiler and the processor still apply.

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase7
lake build
lake build runequations
python measure_equations.py
```
