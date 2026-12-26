import StringExample
import ReadFormula
open FluxWitnessP7 FluxWitnessP9
-- the rounding constants, computed from the programs
#eval constant [⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% stringCell)
#eval constant [⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% firstCell)
#print fundamental
#check @fundamental_nonneg
#check @cheb_weights
#check @wave_stable
#print WaveSolution
#check @wave_unique
#check @wave_exists
#print Data
#check @wave_error
#print axioms FluxWitnessP9.rot_symm
#print axioms FluxWitnessP9.cheb_weights
#print axioms FluxWitnessP9.weights_total
#print axioms FluxWitnessP9.fundamental_nonneg
#print axioms FluxWitnessP9.push_bound
#print axioms FluxWitnessP9.wave_stable
#print axioms FluxWitnessP9.string_stable
#print axioms FluxWitnessP9.wave_unique
#print axioms FluxWitnessP9.wave_exists
#print axioms FluxWitnessP9.fixed_end
#print axioms FluxWitnessP9.step_defect
#print axioms FluxWitnessP9.first_defect
#print axioms FluxWitnessP9.wave_error
#print axioms FluxWitnessP9.sine_string
