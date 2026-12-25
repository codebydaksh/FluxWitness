import Lake
open Lake DSL
package fluxwitness_phase4 where
  -- share the downloaded packages with RC2 and the earlier phases
  packagesDir := "../rc2/lean/.lake/packages"
-- Phases 2 and 3, and through them the frozen RC2 proofs, are used as they are, by path.
require fluxwitness_phase3 from "../phase3"
@[default_target] lean_lib FluxWitnessPhase4 where
  roots := #[`WaveGain, `GainBounds, `CosineSeries, `SeriesBound, `SeriesRun, `SmoothProfile, `Phase4Audit]
