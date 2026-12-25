import Lake
open Lake DSL
package fluxwitness_phase3 where
  -- share the downloaded packages with RC2 and Phase 2
  packagesDir := "../rc2/lean/.lake/packages"
-- Phase 2, and through it the frozen RC2 proofs, are used as they are, by path.
require fluxwitness_phase2 from "../phase2"
lean_exe rungiven where
  root := `RunGiven
lean_exe rungrid where
  root := `RunGrid
@[default_target] lean_lib FluxWitnessPhase3 where
  roots := #[`GeneralSolver, `WideBridge, `EulerRounding, `StepRounding, `GeneralRun,
    `GeneralBound, `Waves,
    `WaveSolution, `WavesBound, `Benchmark400, `BenchmarkWaves, `FourTermRun, `Phase3Audit]
