import Lake
open Lake DSL
package fluxwitness_phase8 where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- The earlier phases are used as they are, by path.
require fluxwitness_phase5 from "../phase5"
@[default_target] lean_lib FluxWitnessPhase8 where
  roots := #[`HeatUnique, `WaveDecay, `FixedTimeSum, `FixedTime, `BenchmarkUnique,
    `Phase8Audit]
