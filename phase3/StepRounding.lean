import EulerRounding
import proofs.heat_stored_parameter_bridge

/-! Rounding error of one full Heun step, on a grid of any size. -/

set_option autoImplicit false

namespace FluxWitnessP3
open heat_1d.FiniteGrid

section
variable {R : ℝ → ℝ} {u η M D τ q : ℝ}

/-- The setting for the second stage, whose data may exceed `M` by the first stage's error. -/
theorem Setting.grow (s : Setting R u η M D τ q) :
    Setting R u η (M + 43/4 * (u * M)) D τ q where
  u0 := s.u0
  u1 := s.u1
  η0 := s.η0
  law := s.law
  M0 := by have := mul_nonneg s.u0 s.M0; linarith [s.M0]
  D0 := s.D0
  τ0 := s.τ0
  q0 := s.q0
  stable := s.stable
  small := by
    have h := s.small
    have h1 : 0 ≤ u * (43/4 * (u * M)) :=
      mul_nonneg s.u0 (mul_nonneg (by norm_num) (mul_nonneg s.u0 s.M0))
    linarith

/-- The exact stage does not enlarge differences. -/
theorem Setting.exactEuler_diff (s : Setting R u η M D τ q) (l c r l' c' r' B : ℝ)
    (hl : |l - l'| ≤ B) (hc : |c - c'| ≤ B) (hr : |r - r'| ≤ B) :
    |exactEuler D q τ l c r - exactEuler D q τ l' c' r'| ≤ B := by
  obtain ⟨κ0, κ1⟩ := s.factor
  have h := average_bound (τ * D / q) (l - l') (c - c') (r - r') B κ0 κ1 hl hc hr
  rw [exactEuler_eq, exactEuler_eq]
  rw [show c + τ * D / q * (r - 2 * c + l) - (c' + τ * D / q * (r' - 2 * c' + l')) =
    c - c' + τ * D / q * (r - r' - 2 * (c - c') + (l - l')) by ring]
  exact h

theorem Setting.exactEuler_bound (s : Setting R u η M D τ q) (l c r B : ℝ)
    (hl : |l| ≤ B) (hc : |c| ≤ B) (hr : |r| ≤ B) : |exactEuler D q τ l c r| ≤ B := by
  obtain ⟨κ0, κ1⟩ := s.factor
  rw [exactEuler_eq]
  exact average_bound _ l c r B κ0 κ1 hl hc hr

/-- One Heun step with every operation rounded, on a grid of `n` cells. -/
noncomputable def roundedHeun {n : Nat} (R : ℝ → ℝ) (D q τ : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  let w := fun j => roundedEuler R D q τ (v (left j)) (v j) (v (right j))
  R (R (v i / 2) + R (roundedEuler R D q τ (w (left i)) (w i) (w (right i)) / 2))

/-- **One Heun step.** The rounding error is at most `12 u M`, for every grid size. -/
theorem heun_rounding (s : Setting R u η M D τ q) {n : Nat} (v : Fin n → ℝ)
    (hv : ∀ j, |v j| ≤ M) (hrep : ∀ x, R (R x) = R x) (hvrep : ∀ j, R (v j) = v j)
    (hhalf : ∀ x, R x = x → |R (x / 2) - x / 2| ≤ η) (i : Fin n) :
    |roundedHeun R D q τ v i - storedHeun D τ q v i| ≤ 12 * (u * M) := by
  have hM := s.M0
  have he : 0 ≤ u * M := mul_nonneg s.u0 s.M0
  have hη := s.eta_le
  have he2 : u * (u * M) ≤ 1/1000 * (u * M) := mul_le_mul_of_nonneg_right s.u1 he
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w =
    fun j => roundedEuler R D q τ (v (left j)) (v j) (v (right j)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℝ, x =
    fun j => exactEuler D q τ (v (left j)) (v j) (v (right j)) := ⟨_, rfl⟩
  have wx (j : Fin n) : |w j - x j| ≤ 43/4 * (u * M) := by
    rw [hw, hx]
    exact (euler_rounding s _ _ _ (hv _) (hv _) (hv _)).1
  have bx (j : Fin n) : |x j| ≤ M := by
    rw [hx]
    exact s.exactEuler_bound _ _ _ M (hv _) (hv _) (hv _)
  have bw (j : Fin n) : |w j| ≤ M + 43/4 * (u * M) := by
    have h := abs_add_le (w j - x j) (x j)
    rw [sub_add_cancel] at h
    linarith [wx j, bx j]
  obtain ⟨t, ht⟩ : ∃ t, t = roundedEuler R D q τ (w (left i)) (w i) (w (right i)) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = exactEuler D q τ (x (left i)) (x i) (x (right i)) := ⟨_, rfl⟩
  have tz : |t - z| ≤ 2162/100 * (u * M) := by
    have h1 := (euler_rounding s.grow _ _ _ (bw (left i)) (bw i) (bw (right i))).1
    have h2 := s.exactEuler_diff _ _ _ _ _ _ _ (wx (left i)) (wx i) (wx (right i))
    have h3 := abs_add_le (t - exactEuler D q τ (w (left i)) (w i) (w (right i)))
      (exactEuler D q τ (w (left i)) (w i) (w (right i)) - z)
    rw [sub_add_sub_cancel] at h3
    rw [← ht] at h1
    rw [← hz] at h2
    nlinarith
  have bz : |z| ≤ M := by
    rw [hz]
    exact s.exactEuler_bound _ _ _ M (bx _) (bx _) (bx _)
  have trep : R t = t := by
    rw [ht]
    exact hrep _
  have ha := hhalf (v i) (hvrep i)
  have hb := hhalf t trep
  have half (y : ℝ) : |y / 2| = |y| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have near : |R (v i / 2) + R (t / 2) - (v i + z) / 2| ≤ 10813/1000 * (u * M) := by
    have h1 := abs_add_le (R (v i / 2) - v i / 2) (R (t / 2) - t / 2)
    have h2 := abs_add_le (R (v i / 2) - v i / 2 + (R (t / 2) - t / 2)) ((t - z) / 2)
    rw [half] at h2
    rw [show R (v i / 2) - v i / 2 + (R (t / 2) - t / 2) + (t - z) / 2 =
      R (v i / 2) + R (t / 2) - (v i + z) / 2 by ring] at h2
    linarith
  have mean : |(v i + z) / 2| ≤ M := by
    rw [half]
    linarith [abs_add_le (v i) z, hv i]
  have size : |R (v i / 2) + R (t / 2)| ≤ 1 * M + 10813/1000 * (u * M) := by
    have h := abs_add_le (R (v i / 2) + R (t / 2) - (v i + z) / 2) ((v i + z) / 2)
    rw [sub_add_cancel] at h
    linarith
  have last := s.rnd (R (v i / 2) + R (t / 2)) 1 (10813/1000) (by norm_num) size
  have e1 : roundedHeun R D q τ v i = R (R (v i / 2) + R (t / 2)) := by
    rw [ht, hw]
    rfl
  have e2 : storedHeun D τ q v i = (v i + z) / 2 := by
    rw [hz, hx]
    rfl
  rw [e1, e2]
  have h := abs_add_le (R (R (v i / 2) + R (t / 2)) - (R (v i / 2) + R (t / 2)))
    (R (v i / 2) + R (t / 2) - (v i + z) / 2)
  rw [sub_add_sub_cancel] at h
  linarith

end
end FluxWitnessP3
