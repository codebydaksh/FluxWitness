import TimeSum

/-! Integrals over the small square `[0, ε]²`, one variable at a time. -/
namespace FluxWitnessP9c
open MeasureTheory

noncomputable def square (ε : ℝ) (F : ℝ → ℝ → ℝ) : ℝ := ∫ y in (0:ℝ)..ε, ∫ x in (0:ℝ)..ε, F x y

/-- Continuous in both variables together. -/
def Cont (F : ℝ → ℝ → ℝ) : Prop := Continuous fun p : ℝ × ℝ => F p.1 p.2

theorem Cont.left {F : ℝ → ℝ → ℝ} (h : Cont F) (y : ℝ) : Continuous fun x => F x y :=
  h.comp (Continuous.prodMk continuous_id continuous_const)

theorem Cont.inner {F : ℝ → ℝ → ℝ} (h : Cont F) (c d : ℝ) : Continuous fun y => ∫ x in c..d, F x y :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun y x => F x y)
    (h.comp (Continuous.prodMk continuous_snd continuous_fst)) c d

theorem square_mono {ε : ℝ} (ε0 : 0 ≤ ε) {F G : ℝ → ℝ → ℝ} (hF : Cont F) (hG : Cont G)
    (h : ∀ x ∈ Set.Icc 0 ε, ∀ y ∈ Set.Icc 0 ε, F x y ≤ G x y) : square ε F ≤ square ε G :=
  intervalIntegral.integral_mono_on ε0 ((hF.inner 0 ε).intervalIntegrable _ _) ((hG.inner 0 ε).intervalIntegrable _ _) fun y hy =>
    intervalIntegral.integral_mono_on ε0 ((hF.left y).intervalIntegrable _ _) ((hG.left y).intervalIntegrable _ _) fun x hx => h x hx y hy

theorem square_add {ε : ℝ} {F G : ℝ → ℝ → ℝ} (hF : Cont F) (hG : Cont G) :
    square ε (fun x y => F x y + G x y) = square ε F + square ε G := by
  unfold square
  rw [← intervalIntegral.integral_add ((hF.inner 0 ε).intervalIntegrable _ _) ((hG.inner 0 ε).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun y _ => intervalIntegral.integral_add ((hF.left y).intervalIntegrable _ _) ((hG.left y).intervalIntegrable _ _)

theorem square_mul {ε : ℝ} (c : ℝ) (F : ℝ → ℝ → ℝ) : square ε (fun x y => c * F x y) = c * square ε F := by
  simp only [square, intervalIntegral.integral_const_mul]

theorem square_const (ε c : ℝ) : square ε (fun _ _ => c) = c * ε^2 := by
  simp only [square, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

theorem square_prod (ε : ℝ) (f g : ℝ → ℝ) :
    square ε (fun x y => f x * g y) = (∫ x in (0:ℝ)..ε, f x) * ∫ y in (0:ℝ)..ε, g y := by
  simp only [square, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]

theorem square_sum {ε : ℝ} {α : Type*} (s : Finset α) (F : α → ℝ → ℝ → ℝ) (h : ∀ i ∈ s, Cont (F i)) :
    square ε (fun x y => ∑ i ∈ s, F i x y) = ∑ i ∈ s, square ε (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [square]
  | insert i s hi ih =>
    have hs : Cont fun x y => ∑ j ∈ s, F j x y := by
      unfold Cont
      exact continuous_finsetSum _ fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    rw [square_add (h i (Finset.mem_insert_self _ _)) hs, ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem Cont.plus {F G : ℝ → ℝ → ℝ} (hF : Cont F) (hG : Cont G) : Cont fun x y => F x y + G x y := Continuous.add hF hG
theorem Cont.scale {F : ℝ → ℝ → ℝ} (hF : Cont F) (c : ℝ) : Cont fun x y => c * F x y := Continuous.mul continuous_const hF

theorem square_four {ε : ℝ} (c0 c1 c2 c3 : ℝ) {F0 F1 F2 F3 : ℝ → ℝ → ℝ} (h0 : Cont F0) (h1 : Cont F1) (h2 : Cont F2) (h3 : Cont F3) :
    square ε (fun x y => c0 * F0 x y + (c1 * F1 x y + (c2 * F2 x y + c3 * F3 x y))) =
      c0 * square ε F0 + (c1 * square ε F1 + (c2 * square ε F2 + c3 * square ε F3)) := by
  rw [square_add (h0.scale c0) ((h1.scale c1).plus ((h2.scale c2).plus (h3.scale c3))), square_add (h1.scale c1) ((h2.scale c2).plus (h3.scale c3)),
    square_add (h2.scale c2) (h3.scale c3), square_mul, square_mul, square_mul, square_mul]

/-- `∫ dx / (q² + p² x²)` from `0`. -/
theorem integral_arctan (p q c d : ℝ) (p0 : 0 < p) (q0 : 0 < q) :
    ∫ x in c..d, 1 / (q^2 + p^2 * x^2) = (Real.arctan (p*d/q) - Real.arctan (p*c/q)) / (p*q) := by
  have pos (x : ℝ) : q^2 + p^2 * x^2 ≠ 0 := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arctan (p*x/q) / (p*q))]
  · ring
  · intro x _
    have h := ((((hasDerivAt_id x).const_mul p).div_const q).arctan).div_const (p*q)
    convert h using 1
    have := pos x
    have h2 : 1 + (p * id x / q)^2 ≠ 0 := by positivity
    simp only [id] at h2 ⊢
    field_simp
    simp
  · exact (Continuous.div continuous_const (by fun_prop) pos).intervalIntegrable _ _

theorem arctan_lower {z : ℝ} (z0 : 0 < z) : Real.pi / 2 - 1/z ≤ Real.arctan z := by
  have h := Real.arctan_inv_of_pos z0
  have h2 : Real.arctan z⁻¹ ≤ z⁻¹ := by
    have := Real.arctan_lt_self (inv_pos.mpr z0)
    exact this.le
  rw [one_div]; linarith
end FluxWitnessP9c
