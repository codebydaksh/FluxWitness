import WavesBound

/-! Every cosine wave is multiplied by a fixed number in each exact step.

On the cell-centred grid with reflecting ends, wave `m` has the values `cos((2i+1)θ)` with
`θ = m π / (2n)`. One exact Heun step multiplies them by `gain (D τ / q) θ`. So the method error of
a wave is known exactly, and high waves need no estimate at all. -/

set_option autoImplicit false

namespace FluxWitnessP4
open heat_1d.FiniteGrid

/-- The damping number of one Euler stage: `4 r sin² θ`. -/
noncomputable def damp (r θ : ℝ) : ℝ := 4 * r * Real.sin θ ^ 2

/-- The factor of one Heun step: `1 - z + z²/2` with `z = 4 r sin² θ`. -/
noncomputable def gain (r θ : ℝ) : ℝ := 1 - damp r θ + damp r θ ^ 2 / 2

/-- Wave `m` at the cell centres. -/
noncomputable def wave (n m : Nat) (i : Fin n) : ℝ :=
  Real.cos ((2 * (i.val : ℝ) + 1) * (m * Real.pi / (2 * n)))

/-- The second difference of a wave, with the reflecting ends of the program. -/
theorem wave_second_difference {n : Nat} (m : Nat) (i : Fin n) :
    wave n m (right i) - 2 * wave n m i + wave n m (left i) =
      -(4 * Real.sin (m * Real.pi / (2 * n)) ^ 2) * wave n m i := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    exact_mod_cast this.ne'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = m * Real.pi / (2 * n) := ⟨_, rfl⟩
  have hr : wave n m (right i) = Real.cos ((2 * (i.val : ℝ) + 1) * θ + 2 * θ) := by
    unfold wave right
    rw [← hθ]
    split_ifs with h
    · push_cast
      congr 1
      ring
    · have hi : (i.val : ℝ) + 1 = n := by
        have : i.val + 1 = n := by omega
        exact_mod_cast this
      have e2 : (n : ℝ) * (2 * θ) = m * Real.pi := by
        rw [hθ]
        field_simp
      have a : (2 * (i.val : ℝ) + 1) * θ = m * Real.pi - θ := by
        rw [← e2, ← hi]
        ring
      have b : (2 * (i.val : ℝ) + 1) * θ + 2 * θ = m * Real.pi + θ := by
        rw [a]
        ring
      rw [b, a, Real.cos_sub, Real.cos_add, Real.sin_nat_mul_pi]
      ring
  have hl : wave n m (left i) = Real.cos ((2 * (i.val : ℝ) + 1) * θ - 2 * θ) := by
    unfold wave left
    rw [← hθ]
    by_cases h : i.val = 0
    · simp only [h, Nat.zero_sub, Nat.cast_zero]
      rw [show (2 * (0:ℝ) + 1) * θ - 2 * θ = -((2 * (0:ℝ) + 1) * θ) by ring, Real.cos_neg]
    · have h1 : ((i.val - 1 : Nat) : ℝ) = (i.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [h1]
      congr 1
      ring
  have hi : wave n m i = Real.cos ((2 * (i.val : ℝ) + 1) * θ) := by
    unfold wave
    rw [← hθ]
  rw [hr, hl, hi, ← hθ, Real.cos_add, Real.cos_sub, Real.cos_two_mul]
  have hs := Real.sin_sq_add_cos_sq θ
  have : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
  rw [this]
  ring

theorem storedEuler_wave {n : Nat} (D τ q c : ℝ) (m : Nat) :
    storedEuler D τ q (fun i : Fin n => c * wave n m i) =
      fun i => (1 - damp (D * τ / q) (m * Real.pi / (2 * n))) * (c * wave n m i) := by
  funext i
  have h := wave_second_difference m i
  unfold storedEuler
  rw [show c * wave n m (right i) - 2 * (c * wave n m i) + c * wave n m (left i) =
    c * (wave n m (right i) - 2 * wave n m i + wave n m (left i)) by ring, h]
  unfold damp
  ring

/-- **One exact Heun step multiplies a wave by its gain.** -/
theorem storedHeun_wave {n : Nat} (D τ q c : ℝ) (m : Nat) :
    storedHeun D τ q (fun i : Fin n => c * wave n m i) =
      fun i => gain (D * τ / q) (m * Real.pi / (2 * n)) * (c * wave n m i) := by
  unfold storedHeun
  rw [storedEuler_wave]
  have h := storedEuler_wave (n := n) D τ q
    ((1 - damp (D * τ / q) (m * Real.pi / (2 * n))) * c) m
  funext i
  have e : (fun i : Fin n => (1 - damp (D * τ / q) (m * Real.pi / (2 * n))) * (c * wave n m i)) =
      fun i => (1 - damp (D * τ / q) (m * Real.pi / (2 * n))) * c * wave n m i := by
    funext j
    ring
  rw [e, h]
  unfold gain
  ring

/-- Factor of wave `m` after `K` steps. `D`, `q` and `τ` are the stored parameters. -/
noncomputable def totalGain (D q : ℝ) (τ : Nat → ℝ) (n m K : Nat) : ℝ :=
  ∏ j ∈ Finset.range K, gain (D * τ j / q) (m * Real.pi / (2 * n))

/-- **`K` exact steps multiply a wave by its total gain.** -/
theorem evolve_wave {n : Nat} (D q h : ℝ) (τ : Nat → ℝ) (hh : h ≠ 0) (hq : q ≠ 0) (m K : Nat) :
    evolve (effectiveDiffusivity D h q) h τ (wave n m) K =
      fun i => totalGain D q τ n m K * wave n m i := by
  induction K with
  | zero =>
    funext i
    simp [evolve, totalGain]
  | succ K ih =>
    simp only [evolve]
    rw [ih, ← storedHeun_eq D (τ K) h q _ hh hq, storedHeun_wave]
    funext i
    unfold totalGain
    rw [Finset.prod_range_succ]
    ring

/-- Within the stability limit the damping number lies in `[0, 2]`. -/
theorem damp_range (r θ : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) : 0 ≤ damp r θ ∧ damp r θ ≤ 2 := by
  have hs := Real.sin_sq_le_one θ
  have hs0 := sq_nonneg (Real.sin θ)
  unfold damp
  constructor
  · positivity
  · nlinarith [mul_nonneg h0 hs0]

/-- Within the stability limit every gain lies in `[0, 1]`. -/
theorem gain_range (r θ : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) : 0 ≤ gain r θ ∧ gain r θ ≤ 1 := by
  obtain ⟨z0, z2⟩ := damp_range r θ h0 h1
  unfold gain
  constructor <;> nlinarith [sq_nonneg (damp r θ - 1)]

theorem totalGain_range (D q : ℝ) (τ : Nat → ℝ) (n m K : Nat)
    (hr : ∀ j, j < K → 0 ≤ D * τ j / q ∧ D * τ j / q ≤ 1/2) :
    0 ≤ totalGain D q τ n m K ∧ totalGain D q τ n m K ≤ 1 := by
  induction K with
  | zero => simp [totalGain]
  | succ K ih =>
    obtain ⟨a0, a1⟩ := ih (fun j hj => hr j (by omega))
    obtain ⟨g0, g1⟩ := gain_range (D * τ K / q) (m * Real.pi / (2 * n)) (hr K (by omega)).1
      (hr K (by omega)).2
    have e : totalGain D q τ n m (K+1) =
        totalGain D q τ n m K * gain (D * τ K / q) (m * Real.pi / (2 * n)) := by
      unfold totalGain
      rw [Finset.prod_range_succ]
    rw [e]
    exact ⟨mul_nonneg a0 g0, mul_le_one₀ a1 g0 g1⟩

end FluxWitnessP4
