import WaveKernel

/-! The sum of squares with two independent variables.

Phase 9 has `2 c² + s² (z + 1/z)`. Here `2` becomes `P + 1/P` with a second variable `P`. The trace is the one of
`g D g⁻¹ D'` with a rotation `g` and two unrelated diagonal matrices `D`, `D'`. -/

set_option autoImplicit false

namespace FluxWitnessP9b
open Polynomial Finset FluxWitnessP9

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- One diagonal entry, written with the weights. -/
theorem diag_two (c s : ℝ) (P P' Q Q' : R) (p q : ℕ) (hP : P * P' = 1) (hQ : Q * Q' = 1) :
    diagEntry (algebraMap ℝ R (c^2) * P + algebraMap ℝ R (s^2) * Q)
      (algebraMap ℝ R (c*s) * (Q - P)) (algebraMap ℝ R (c*s) * (P' - Q'))
      (algebraMap ℝ R (s^2) * Q' + algebraMap ℝ R (c^2) * P') p q =
        ∑ j ∈ range (p+q+1), algebraMap ℝ R (weight c s p q j) * (P^j * P'^q * Q^p * Q'^j) := by
  obtain ⟨u, hu⟩ : ∃ u : R[X], u = C (P * Q') * (C (algebraMap ℝ R c) * X + C (algebraMap ℝ R (-s))) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : R[X], v = C (algebraMap ℝ R s) * X + C (algebraMap ℝ R c) := ⟨_, rfl⟩
  have am (r : ℝ) : algebraMap ℝ R[X] r = C (algebraMap ℝ R r) := rfl
  have pp : (C P * C P' : R[X]) = 1 := by rw [← C_mul, hP, C_1]
  have qq : (C Q * C Q' : R[X]) = 1 := by rw [← C_mul, hQ, C_1]
  have f1 : (C (algebraMap ℝ R (c^2) * P + algebraMap ℝ R (s^2) * Q) * X +
      C (algebraMap ℝ R (c*s) * (Q - P)) : R[X]) =
        C Q * (algebraMap ℝ R[X] c * u + algebraMap ℝ R[X] s * v) := by
    rw [hu, hv, am, am]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg]
    linear_combination (-(C (algebraMap ℝ R c))^2 * C P * X +
      C (algebraMap ℝ R c) * C (algebraMap ℝ R s) * C P) * qq
  have f2 : (C (algebraMap ℝ R (c*s) * (P' - Q')) * X +
      C (algebraMap ℝ R (s^2) * Q' + algebraMap ℝ R (c^2) * P') : R[X]) =
        C P' * (algebraMap ℝ R[X] (-s) * u + algebraMap ℝ R[X] c * v) := by
    rw [hu, hv, am, am]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg]
    linear_combination (C (algebraMap ℝ R c) * C (algebraMap ℝ R s) * C Q' * X -
      (C (algebraMap ℝ R s))^2 * C Q') * pp
  have mono (j l : ℕ) : (u^j * v^l).coeff p = (P * Q')^j * algebraMap ℝ R (rotInv c s j l p) := by
    have e : u^j * v^l = C ((P * Q')^j) *
        ((C c * X + C (-s))^j * (C s * X + C c)^l : ℝ[X]).map (algebraMap ℝ R) := by
      rw [hu, hv]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C, map_X, mul_pow,
        map_pow, map_mul]
      ring
    rw [e, coeff_C_mul, coeff_map]
    rfl
  unfold diagEntry
  rw [f1, f2, mul_pow, mul_pow, mul_mul_mul_comm, forms_power, ← map_pow, ← map_pow, ← C_mul,
    coeff_C_mul, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [am, coeff_C_mul, mono]
  unfold weight
  rw [map_mul]
  ring

/-- **The sum of squares with two variables.** -/
theorem cheb_two (c s : ℝ) (h : c^2 + s^2 = 1) (P P' Q Q' : R) (hP : P * P' = 1) (hQ : Q * Q' = 1)
    (k : ℕ) :
    cheb (algebraMap ℝ R (c^2) * (P + P') + algebraMap ℝ R (s^2) * (Q + Q')) k =
      ∑ x ∈ antidiagonal k, ∑ j ∈ range (k+1),
        algebraMap ℝ R (weight c s x.1 x.2 j) * (P^j * P'^x.2 * Q^x.1 * Q'^j) := by
  obtain ⟨α, hα⟩ : ∃ α : R, α = algebraMap ℝ R (c^2) * P + algebraMap ℝ R (s^2) * Q := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : R, β = algebraMap ℝ R (c*s) * (Q - P) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : R, γ = algebraMap ℝ R (c*s) * (P' - Q') := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : R, δ = algebraMap ℝ R (s^2) * Q' + algebraMap ℝ R (c^2) * P' := ⟨_, rfl⟩
  have one : (algebraMap ℝ R c)^2 + (algebraMap ℝ R s)^2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  have det : α * δ - β * γ = 1 := by
    rw [hα, hβ, hγ, hδ]
    simp only [map_mul, map_pow]
    linear_combination ((algebraMap ℝ R c)^2 + (algebraMap ℝ R s)^2 + 1) * one +
      ((algebraMap ℝ R c)^4 + (algebraMap ℝ R c)^2 * (algebraMap ℝ R s)^2) * hP +
      ((algebraMap ℝ R s)^4 + (algebraMap ℝ R c)^2 * (algebraMap ℝ R s)^2) * hQ
  have tr : algebraMap ℝ R (c^2) * (P + P') + algebraMap ℝ R (s^2) * (Q + Q') = α + δ := by
    rw [hα, hδ]
    ring
  have key : ∀ k, cheb (α + δ) k = powerTrace α β γ δ k ∧
      cheb (α + δ) (k+1) = powerTrace α β γ δ (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨(trace_zero _ _ _ _).symm, (trace_one _ _ _ _).symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [trace_rec, det, one_mul, ← ih.1, ← ih.2]
      rfl
  rw [tr, (key k).1]
  unfold powerTrace
  refine sum_congr rfl fun x hx => ?_
  rw [hα, hβ, hγ, hδ, diag_two c s P P' Q Q' x.1 x.2 hP hQ, mem_antidiagonal.mp hx]

end FluxWitnessP9b
