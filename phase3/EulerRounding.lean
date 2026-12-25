import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/-! Rounding error of one Euler stage, for real numbers and any rounding function `R` with
`|R x - x| ≤ u |x| + η`.

Nothing here depends on the grid size, the spacing, the diffusivity or the timestep. The stability
limit `2 D τ ≤ q` is what keeps the constant small: it bounds the factor `D τ / q` by one half. -/

set_option autoImplicit false

namespace FluxWitnessP3

/-- The rounding law and the sizes under which the analysis runs. `q` is the stored squared spacing
and `M` bounds the data. `small` says that underflow is negligible next to `u M`. -/
structure Setting (R : ℝ → ℝ) (u η M D τ q : ℝ) : Prop where
  u0 : 0 ≤ u
  u1 : u ≤ 1/1000
  η0 : 0 ≤ η
  law : ∀ x, |R x - x| ≤ u * |x| + η
  M0 : 0 ≤ M
  D0 : 0 ≤ D
  τ0 : 0 ≤ τ
  q0 : 0 < q
  stable : 2 * D * τ ≤ q
  small : (q + τ + 10) * η ≤ u * M / 100

section
variable {R : ℝ → ℝ} {u η M D τ q : ℝ}

theorem Setting.eta_le (s : Setting R u η M D τ q) : η ≤ u * M / 1000 := by
  have h := s.small
  have h1 : 0 ≤ (q + τ) * η := mul_nonneg (add_nonneg s.q0.le s.τ0) s.η0
  nlinarith

theorem Setting.q_eta (s : Setting R u η M D τ q) : q * η ≤ u * M / 100 := by
  have h := s.small
  have h1 : 0 ≤ (τ + 10) * η := mul_nonneg (by linarith [s.τ0]) s.η0
  nlinarith

theorem Setting.tau_eta (s : Setting R u η M D τ q) : τ * η ≤ u * M / 100 := by
  have h := s.small
  have h1 : 0 ≤ (q + 10) * η := mul_nonneg (by linarith [s.q0]) s.η0
  nlinarith

/-- Rounding a number of size `a M + b u M`. -/
theorem Setting.rnd (s : Setting R u η M D τ q) (x a b : ℝ) (hb : 0 ≤ b)
    (hx : |x| ≤ a * M + b * (u * M)) :
    |R x - x| ≤ (a + b/1000 + 1/1000) * (u * M) := by
  have h1 := s.law x
  have h2 := mul_le_mul_of_nonneg_left hx s.u0
  have h3 := s.eta_le
  have he : 0 ≤ u * M := mul_nonneg s.u0 s.M0
  have h4 : u * (b * (u * M)) ≤ 1/1000 * (b * (u * M)) :=
    mul_le_mul_of_nonneg_right s.u1 (mul_nonneg hb he)
  nlinarith

/-- The exact Euler combination is an average, so it does not exceed the data. -/
theorem average_bound (κ l c r B : ℝ) (h0 : 0 ≤ κ) (h1 : κ ≤ 1/2)
    (hl : |l| ≤ B) (hc : |c| ≤ B) (hr : |r| ≤ B) :
    |c + κ * (r - 2 * c + l)| ≤ B := by
  have e : c + κ * (r - 2 * c + l) = (1 - 2 * κ) * c + κ * l + κ * r := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - 2 * κ)]
  nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1 - 2 * κ),
    mul_le_mul_of_nonneg_left hl h0, mul_le_mul_of_nonneg_left hr h0]

/-- The factor `D τ / q`. -/
theorem Setting.factor (s : Setting R u η M D τ q) : 0 ≤ τ * D / q ∧ τ * D / q ≤ 1/2 := by
  constructor
  · exact div_nonneg (mul_nonneg s.τ0 s.D0) s.q0.le
  · rw [div_le_iff₀ s.q0]
    linarith [s.stable]

/-- The six rounded operations of one Euler stage, in the order of the program. -/
noncomputable def roundedEuler (R : ℝ → ℝ) (D q τ l c r : ℝ) : ℝ :=
  R (c + R (τ * R (D * R (R (R (r - 2 * c) + l) / q))))

/-- The same expression without rounding. -/
noncomputable def exactEuler (D q τ l c r : ℝ) : ℝ := c + τ * (D * ((r - 2 * c + l) / q))

theorem exactEuler_eq (D q τ l c r : ℝ) :
    exactEuler D q τ l c r = c + τ * D / q * (r - 2 * c + l) := by
  unfold exactEuler
  ring

/-- **One Euler stage.** Rounding error at most `(43/4) u M`, and a size bound for every operand
that is rounded on the way. -/
theorem euler_rounding (s : Setting R u η M D τ q) (l c r : ℝ)
    (hl : |l| ≤ M) (hc : |c| ≤ M) (hr : |r| ≤ M) :
    |roundedEuler R D q τ l c r - exactEuler D q τ l c r| ≤ 43/4 * (u * M) ∧
    |r - 2 * c| ≤ 3 * M ∧
    |R (r - 2 * c) + l| ≤ 5 * M ∧
    |R (R (r - 2 * c) + l)| ≤ 5 * M ∧
    |τ * R (D * R (R (R (r - 2 * c) + l) / q))| ≤ 3 * M ∧
    |c + R (τ * R (D * R (R (R (r - 2 * c) + l) / q)))| ≤ 2 * M := by
  have hM := s.M0
  have he : 0 ≤ u * M := mul_nonneg s.u0 s.M0
  have heM : u * M ≤ M / 1000 := by nlinarith [s.u1]
  obtain ⟨κ0, κ1⟩ := s.factor
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = τ * D / q := ⟨_, rfl⟩
  rw [← hκ] at κ0 κ1
  -- r - 2c
  have b1 : |r - 2 * c| ≤ 3 * M := by
    have h := abs_sub r (2 * c)
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith
  obtain ⟨s1, hs1⟩ : ∃ x, x = R (r - 2 * c) := ⟨_, rfl⟩
  have e1 : |s1 - (r - 2 * c)| ≤ 3001/1000 * (u * M) := by
    have h := s.rnd (r - 2 * c) 3 0 le_rfl (by linarith)
    rw [← hs1] at h
    linarith
  -- ... + l
  have bS : |r - 2 * c + l| ≤ 4 * M := (abs_add_le _ _).trans (by linarith)
  have b2 : |s1 + l| ≤ 4 * M + 3001/1000 * (u * M) := by
    have h := abs_add_le (s1 - (r - 2 * c)) (r - 2 * c + l)
    rw [show s1 - (r - 2 * c) + (r - 2 * c + l) = s1 + l by ring] at h
    linarith
  obtain ⟨y, hy⟩ : ∃ x, x = R (s1 + l) := ⟨_, rfl⟩
  have e2 : |y - (s1 + l)| ≤ 4005/1000 * (u * M) := by
    have h := s.rnd (s1 + l) 4 (3001/1000) (by norm_num) b2
    rw [← hy] at h
    nlinarith
  have eS : |y - (r - 2 * c + l)| ≤ 7006/1000 * (u * M) := by
    have h := abs_add_le (y - (s1 + l)) (s1 - (r - 2 * c))
    rw [show y - (s1 + l) + (s1 - (r - 2 * c)) = y - (r - 2 * c + l) by ring] at h
    linarith
  have by' : |y| ≤ 4 * M + 7006/1000 * (u * M) := by
    have h := abs_add_le (y - (r - 2 * c + l)) (r - 2 * c + l)
    rw [sub_add_cancel] at h
    linarith
  have uy : u * |y| ≤ 4008/1000 * (u * M) := by
    have h := mul_le_mul_of_nonneg_left by' s.u0
    have h' : u * (7006/1000 * (u * M)) ≤ 1/1000 * (7006/1000 * (u * M)) :=
      mul_le_mul_of_nonneg_right s.u1 (by positivity)
    nlinarith
  have κy : |κ * y| ≤ 2 * M + 3503/1000 * (u * M) := by
    rw [abs_mul, abs_of_nonneg κ0]
    have h := mul_le_mul_of_nonneg_right κ1 (abs_nonneg y)
    linarith
  have uκy : u * |κ * y| ≤ 2004/1000 * (u * M) := by
    rw [abs_mul, abs_of_nonneg κ0]
    have h := mul_le_mul_of_nonneg_right κ1 (mul_nonneg s.u0 (abs_nonneg y))
    nlinarith
  -- ... / q, seen after multiplication by τ D
  obtain ⟨x3, hx3⟩ : ∃ x, x = R (y / q) := ⟨_, rfl⟩
  have g3 : |τ * (D * x3) - κ * y| ≤ 2014/1000 * (u * M) := by
    have h := s.law (y / q)
    rw [← hx3, abs_div, abs_of_pos s.q0] at h
    have hτD : 0 ≤ τ * D := mul_nonneg s.τ0 s.D0
    have h' := mul_le_mul_of_nonneg_left h hτD
    have e : τ * (D * x3) - κ * y = τ * D * (x3 - y / q) := by rw [hκ]; ring
    rw [e, abs_mul, abs_of_nonneg hτD]
    have e' : τ * D * (u * (|y| / q) + η) = u * |κ * y| + τ * D * η := by
      rw [abs_mul, abs_of_nonneg κ0, hκ]
      ring
    rw [e'] at h'
    have h2 : τ * D * η ≤ q * η := mul_le_mul_of_nonneg_right (by linarith [s.stable]) s.η0
    linarith [s.q_eta]
  have b3 : |τ * (D * x3)| ≤ 2 * M + 5517/1000 * (u * M) := by
    have h := abs_add_le (τ * (D * x3) - κ * y) (κ * y)
    rw [sub_add_cancel] at h
    linarith
  -- D * ..., seen after multiplication by τ
  obtain ⟨x4, hx4⟩ : ∃ x, x = R (D * x3) := ⟨_, rfl⟩
  have u3 : u * |τ * (D * x3)| ≤ 2006/1000 * (u * M) := by
    have h := mul_le_mul_of_nonneg_left b3 s.u0
    have h' : u * (5517/1000 * (u * M)) ≤ 1/1000 * (5517/1000 * (u * M)) :=
      mul_le_mul_of_nonneg_right s.u1 (by positivity)
    nlinarith
  have g4 : |τ * x4 - τ * (D * x3)| ≤ 2016/1000 * (u * M) := by
    have h := s.law (D * x3)
    rw [← hx4] at h
    have h' := mul_le_mul_of_nonneg_left h s.τ0
    rw [← mul_sub, abs_mul, abs_of_nonneg s.τ0]
    have e' : τ * (u * |D * x3| + η) = u * |τ * (D * x3)| + τ * η := by
      rw [abs_mul τ, abs_of_nonneg s.τ0]
      ring
    rw [e'] at h'
    linarith [s.tau_eta]
  have b4 : |τ * x4| ≤ 2 * M + 7533/1000 * (u * M) := by
    have h := abs_add_le (τ * x4 - τ * (D * x3)) (τ * (D * x3))
    rw [sub_add_cancel] at h
    linarith
  -- τ * ...
  obtain ⟨x5, hx5⟩ : ∃ x, x = R (τ * x4) := ⟨_, rfl⟩
  have g5 : |x5 - τ * x4| ≤ 2009/1000 * (u * M) := by
    have h := s.rnd (τ * x4) 2 (7533/1000) (by norm_num) b4
    rw [← hx5] at h
    nlinarith
  have gS : |κ * y - κ * (r - 2 * c + l)| ≤ 3503/1000 * (u * M) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg κ0]
    have h := mul_le_mul_of_nonneg_right κ1 (abs_nonneg (y - (r - 2 * c + l)))
    linarith
  have total : |x5 - κ * (r - 2 * c + l)| ≤ 9542/1000 * (u * M) := by
    have h1 := abs_add_le (x5 - τ * x4) (τ * x4 - τ * (D * x3))
    have h2 := abs_add_le (x5 - τ * x4 + (τ * x4 - τ * (D * x3))) (τ * (D * x3) - κ * y)
    have h3 := abs_add_le (x5 - τ * x4 + (τ * x4 - τ * (D * x3)) + (τ * (D * x3) - κ * y))
      (κ * y - κ * (r - 2 * c + l))
    rw [show x5 - τ * x4 + (τ * x4 - τ * (D * x3)) + (τ * (D * x3) - κ * y) +
      (κ * y - κ * (r - 2 * c + l)) = x5 - κ * (r - 2 * c + l) by ring] at h3
    linarith
  -- c + ...
  have av := average_bound κ l c r M κ0 κ1 hl hc hr
  have b6 : |c + x5| ≤ 1 * M + 9542/1000 * (u * M) := by
    have h := abs_add_le (x5 - κ * (r - 2 * c + l)) (c + κ * (r - 2 * c + l))
    rw [show x5 - κ * (r - 2 * c + l) + (c + κ * (r - 2 * c + l)) = c + x5 by ring] at h
    linarith
  have g6 := s.rnd (c + x5) 1 (9542/1000) (by norm_num) b6
  subst hs1 hy hx3 hx4 hx5
  refine ⟨?_, b1, by linarith, by linarith, by linarith, by linarith⟩
  unfold roundedEuler
  rw [exactEuler_eq, ← hκ]
  have h := abs_add_le
    (R (c + R (τ * R (D * R (R (R (r - 2 * c) + l) / q)))) -
      (c + R (τ * R (D * R (R (R (r - 2 * c) + l) / q)))))
    (R (τ * R (D * R (R (R (r - 2 * c) + l) / q))) - κ * (r - 2 * c + l))
  rw [show ∀ p x : ℝ, p - (c + x) + (x - κ * (r - 2 * c + l)) =
    p - (c + κ * (r - 2 * c + l)) from fun p x => by ring] at h
  linarith

end
end FluxWitnessP3
