import NominalHeatProfile

/-! The reference used in the final bound is the exact solution of the heat problem. -/

set_option autoImplicit false

namespace FluxWitnessP2
open heat_reference FluxWitnessNominal

/-- `1 + (1/2) exp(-π² t / 3600) cos(π x / 6)`, with `x` measured from the left end of an
interval of length 6. -/
noncomputable def exactSolution (x t : ℝ) : ℝ := 1/2 * profile (1/100) (Real.pi / 6) x t + 1

/-- It solves `u_t = (1/100) u_xx`. -/
theorem exactSolution_heat (x t : ℝ) :
    deriv (fun s => exactSolution x s) t =
      1/100 * deriv (fun y => deriv (fun z => exactSolution z t) y) x := by
  have ht : deriv (fun s => exactSolution x s) t =
      1/2 * deriv (fun s => profile (1/100) (Real.pi / 6) x s) t := by
    have h := ((time_derivative (1/100) (Real.pi / 6) x t).const_mul (1/2)).add_const 1
    exact h.deriv.trans (by rw [(time_derivative (1/100) (Real.pi / 6) x t).deriv])
  have hx (y : ℝ) : deriv (fun z => exactSolution z t) y =
      1/2 * spatialDerivative (1/100) (Real.pi / 6) y t :=
    (((space_derivative (1/100) (Real.pi / 6) y t).const_mul (1/2)).add_const 1).deriv
  rw [ht, funext hx, (time_derivative (1/100) (Real.pi / 6) x t).deriv,
    ((space_second_derivative (1/100) (Real.pi / 6) x t).const_mul (1/2)).deriv]
  ring

/-- It starts from the cosine profile. -/
theorem exactSolution_initial (x : ℝ) :
    exactSolution x 0 = 1/2 * Real.cos (Real.pi / 6 * x) + 1 := by
  rw [exactSolution, initial_value]

/-- Its slope is zero at both ends, `x = 0` and `x = 6`. -/
theorem exactSolution_boundary (t : ℝ) :
    deriv (fun x => exactSolution x t) 0 = 0 ∧ deriv (fun x => exactSolution x t) 6 = 0 := by
  have hx (y : ℝ) : deriv (fun z => exactSolution z t) y =
      1/2 * deriv (fun z => profile (1/100) (Real.pi / 6) z t) y := by
    rw [(space_derivative (1/100) (Real.pi / 6) y t).deriv]
    exact (((space_derivative (1/100) (Real.pi / 6) y t).const_mul (1/2)).add_const 1).deriv
  rw [hx, hx, neumann_left, neumann_right _ 6 _ (by norm_num)]
  norm_num

/-- At time 1 and the centre of cell `i` it is the value used in the RC2 supplement. -/
theorem nominalCell_eq (i : Fin 400) :
    nominalCell i = exactSolution (((i.val : ℝ) + 1/2) * (6/400)) 1 := by
  unfold nominalCell exactSolution profile
  rw [show Real.pi / 6 * (((i.val : ℝ) + 1/2) * (6/400)) =
      Real.pi * (2 * (i.val : ℝ) + 1) / 800 by ring,
    show -(1/100 : ℝ) * (Real.pi / 6)^2 * 1 = -(Real.pi^2/3600) by ring]
  ring

end FluxWitnessP2
