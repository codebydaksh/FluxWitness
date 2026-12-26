import Lake
open Lake DSL
package fluxwitness_phase5 where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase4 from "../phase4"
@[default_target] lean_lib FluxWitnessPhase5 where
  roots := #[`WaveRate, `SumRate, `SchemeRate, `ProgramRate, `Phase5Audit]
