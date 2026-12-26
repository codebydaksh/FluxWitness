# Phase 6: one error theorem for many equations

Phases 2 to 5 are about the heat equation. Phase 6 takes out the part that does not depend on the equation, and uses it
on a second one.

## The general theorem

**`total_error`** (`ErrorCore.lean`) takes four facts about **one** step of a floating-point program:

| Fact | Meaning |
|---|---|
| Rounding | One step of the program is within `ε` of the same step in exact arithmetic, and stays finite |
| Stability | One exact step enlarges distances by at most a factor `G` |
| Consistency | One exact step misses the exact solution by at most `δ_k` |
| Size | The exact solution stays below `A` on the grid |

After `K` steps every value is finite, and the total error is at most

    G^K · (starting error + Σ δ_k + K ε)

The equation does not appear in the theorem. Stability is needed only for values up to a chosen size `M`, so a nonlinear scheme is allowed.

## Check: the heat solver again

`heat_rounding_again` proves the rounding theorem of Phase 3 (`run_rounding`) from the general theorem, with the same constants.

## New equation: transport

`u_t + a u_x = 0` with `a ≥ 0` on a periodic interval of length `L`. The program is the upwind scheme, `TransportSolver.lean`:

    u - c * (u - l)

`c` is the stored Courant number of the step, `l` the value of the left cell.

- **`transport_error`.** For every periodic `C²` profile `f`, any number of cells and any stored Courant numbers in `[0, 1]`,
  the output is finite and within `E + B1 |h Σc - a T| + 12 K (A + E) / 2^53` of the exact solution `f(x - a T)`. Here
  `E = starting error + h² B2/2 · Σ c(1 - c)`, `h = L/n`, and `A`, `B1`, `B2` bound `|f|`, `|f'|`, `|f''|`. At most `10^13` steps.
- **`transport_first_order`.** The scheme part is at most `h B2 / 2` times the distance travelled.
- **`moved_solves`, `moved_unique`.** `f(x - a t)` solves the equation, and it is the only differentiable solution.

This took about 400 lines of proof on top of the general theorem.

## Measured against proved

| Profile | Cells | Steps | Courant | Measured | Bound |
|---|---|---|---|---|---|
| One wave | 100 | 50 | 0.5 | 1.218e-02 | 1.234e-02 |
| One wave | 200 | 100 | 0.5 | 6.130e-03 | 6.169e-03 |
| One wave | 400 | 200 | 0.5 | 3.075e-03 | 3.084e-03 |
| One wave | 400 | 112 | 0.8929 | 6.605e-04 | 6.609e-04 |
| One wave, rounding only | 256 | 256 | 1 | 3.885e-16 | 5.120e-13 |
| Three waves | 200 | 88 | 0.7955 | 2.667e-02 | 2.826e-02 |
| Three waves | 800 | 534 | 0.2996 | 1.343e-02 | 1.382e-02 |

At Courant number 1 the scheme is exact, so only rounding is left. There the bound is about 1,300 times too large.

## What a new equation needs

1. The program for one step, as a Lean function on `Float`.
2. Its rounding error for one step, from `add_ok`, `sub_ok`, `mul_ok`, `div_ok` (`phase3/WideBridge.lean`) and `round_le`.
3. Stability of the exact step. For schemes that average their inputs this is a few lines.
4. Consistency with the exact solution.

## Not covered

- The error is measured in the largest-value norm. Schemes that are stable only in another norm, such as standard schemes for the wave
  equation, need a version of the theorem for that norm.
- Step 2 is still done by hand for each formula.
- The conditions of the earlier phases on Lean's `Float` model, the compiler and the processor still apply.

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase6
lake build
lake build runtransport
python measure_transport.py
```
