import Examples
import PlaneHeat
import Burgers
import TransportSolver
import GeneralSolver
open FluxWitnessP7
-- the calculator on programs of earlier phases and of this one
#eval constant [⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% FluxWitnessP6.upwind)
#eval constant [⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% lineCell)
#eval constant [⟨1/2,0,0⟩, ⟨1/2,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% planeCell)
#eval constant [⟨1,-1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] (formula% burgersCell)
-- the tree is the same program
example (c u l : Float) :
  (formula% FluxWitnessP6.upwind).float (args [c, u, l]) = FluxWitnessP6.upwind c u l := rfl
example (d l c r t q : Float) :
  (formula% FluxWitnessP3.euler).float (args [d, l, c, r, t, q]) = FluxWitnessP3.euler d l c r t q := rfl
#print axioms FluxWitnessP7.analyze_sound
#print axioms FluxWitnessP7.rounding_bound
#print axioms FluxWitnessP7.near_error
#print axioms FluxWitnessP7.taylor_second
#print axioms FluxWitnessP7.line_rounding
#print axioms FluxWitnessP7.line_error
#print axioms FluxWitnessP7.wave_solution
#print axioms FluxWitnessP7.plane_rounding
#print axioms FluxWitnessP7.plane_error
#print axioms FluxWitnessP7.burgers_rounding
#print axioms FluxWitnessP7.burgers_error
