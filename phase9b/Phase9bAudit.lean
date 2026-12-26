import EarlierWork
import FrontValues
import Dimension
import MembraneRun
import StandingWave
import SharpString
import ReadFormula
open FluxWitnessP7 FluxWitnessP9b
-- the rounding constants, computed from the programs
#eval constant [⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% membraneCell)
#eval constant [⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% startCell)
#check @planePush_square
#check @planePush_nonneg
#check @planePush_two_limit
#check @planePush_negative
#check @planePush_layers
#check @planePush_negative_ratio
#check @planePush_negative_near
#check @spacePush_negative
#print gridPush
#check @gridPush_layers
#check @gridPush_negative
#check @gridPush_two
#check @cross_tame
#check @leapfrog_error
#print MembraneSolution
#check @membrane_error
#check @stored_membrane_run
#check @step_sharp
#check @wave_error_sharp
#check @boldo_lemma_two
#check @line_from_plane
#print axioms FluxWitnessP9b.cheb_two
#print axioms FluxWitnessP9b.leapfrog_stable
#print axioms FluxWitnessP9b.leapfrog_error
#print axioms FluxWitnessP9b.respond_weights
#print axioms FluxWitnessP9b.cross_tame
#print axioms FluxWitnessP9b.planePush_square
#print axioms FluxWitnessP9b.planePush_nonneg
#print axioms FluxWitnessP9b.planePush_negative
#print axioms FluxWitnessP9b.planePush_layers
#print axioms FluxWitnessP9b.front_negative
#print axioms FluxWitnessP9b.planePush_negative_ratio
#print axioms FluxWitnessP9b.planePush_negative_near
#print axioms FluxWitnessP9b.spacePush_negative
#print axioms FluxWitnessP9b.gridPush_layers
#print axioms FluxWitnessP9b.gridPush_negative
#print axioms FluxWitnessP9b.gridPush_plane
#print axioms FluxWitnessP9b.gridPush_two
#print axioms FluxWitnessP9b.membrane_core
#print axioms FluxWitnessP9b.membrane_error
#print axioms FluxWitnessP9b.standing_wave
#print axioms FluxWitnessP9b.standing_solves
#print axioms FluxWitnessP9b.stored_membrane_run
#print axioms FluxWitnessP9b.second_scaled
#print axioms FluxWitnessP9b.step_sharp
#print axioms FluxWitnessP9b.start_sharp
#print axioms FluxWitnessP9b.string_tame
#print axioms FluxWitnessP9b.wave_error_sharp
#print axioms FluxWitnessP9b.boldo_shift
#print axioms FluxWitnessP9b.boldo_lemma_two
#print axioms FluxWitnessP9b.line_from_plane
