import Lake
open Lake DSL
package fluxwitness_phase9 where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase7 from "../phase7"
lean_exe runwave where
  root := `RunWave
@[default_target] lean_lib FluxWitnessPhase9 where
  roots := #[`SquareSum, `WaveKernel, `WaveExact, `WaveSolver, `WaveMethod,
    `StringGrid, `WaveError, `StringExample, `Phase9Audit]
