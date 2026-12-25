# Phase 2: the heat solver proved in Lean, with no hypotheses

The solver is written in Lean (`HeatSolver.lean`). The theorem is about that same function `solve`.

**Theorem** (`FluxWitnessP2.stored_run_error`): running `solve` on the 400 stored starting values
returns 400 finite numbers, each within 7.05 × 10⁻⁹ of the exact solution of the heat problem at
time 1. There are no hypotheses. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

`exactSolution` is proved to solve `u_t = (1/100) u_xx`, to start from the cosine profile, and to
have zero slope at both ends.

## Files

| File | Content |
|---|---|
| `HeatSolver.lean` | The solver. Needs only Lean 4.35 |
| `FloatBridge.lean` | Each native `+ - * /`, decoded, is the exact operation and one binary64 rounding. Finiteness is proved |
| `StepAgreement.lean` | One solver step equals `FluxWitnessC2.interpretedStep` (`heun_eq_interpretedStep`) |
| `StartingValues.lean` | The 400 starting values are within 10⁻¹⁵ of the cosine profile. Replaces the Python checker |
| `ExactSolution.lean` | The reference formula solves the heat problem |
| `SolverRun.lean` | 223 steps, and the final bound. `solve_error` holds for any starting values within 10⁻¹⁵ |
| `Phase2Audit.lean` | Statements and axiom lists |
| `compare-with-c.sh` | Compares the Lean solver and the C program bit for bit |
| `kernel-replay/KernelStep.lean` | One full time step recomputed inside the Lean kernel (about 48 s) |

## One change to the solver

The first version computed the step count with `Float.ceil`. That function is `opaque` in Lean 4.35,
so nothing could be proved about `steps`, `dt` or `solve`. `ceilNat` replaces it, using only
operations that have a logical model. Lean proves `steps = 223`. All 400 output cells still equal
the C program bit for bit.

## Build

```
cd rc2/lean
lake exe cache get
cd ../../phase2
lake build
lake exe heatsolver
```

## Proved, measured, trusted

- **Proved:** everything stated above, about Lean's logical model of `Float`.
- **Measured:** the peak error of the run is 7.02705 × 10⁻⁹. The Lean and C outputs agree in all 400 cells.
- **Trusted:** the Lean kernel. When the compiled program is run: Lean's compiler and runtime, the C
  compiler behind it, and the processor. Printing the numbers is also outside the theorem.
- **Not covered:** other grids, other starting profiles, and the C program itself. The RC2 result on the
  C program keeps its own stated assumptions.
