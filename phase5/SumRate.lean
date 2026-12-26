import WaveRate

/-! Sums over all waves of `|a_m| min(1, k_m² η)`.

If `∑ |a_m| k_m²` is finite, the sum is of order `η`. For the cosine coefficients of a twice
continuously differentiable function it is of order `√η`, with an explicit constant. -/

set_option autoImplicit false

namespace FluxWitnessP5
open heat_1d.FiniteGrid heat_grid_bridge heat_reference FluxWitnessP3
open FluxWitnessP2 (dec Fin64)
open FluxWitnessP4

theorem weighted_summable (a : Nat → ℝ) (ha : Summable fun m => |a m|) (L η : ℝ) (hη : 0 ≤ η) :
    Summable fun m => |a m| * min 1 ((waveK L m)^2 * η) :=
  Summable.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (le_min zero_le_one (by positivity)))
    (fun m => mul_le_of_le_one_right (abs_nonneg _) (min_le_left _ _)) ha

theorem sum_second_order (a : Nat → ℝ) (ha : Summable fun m => |a m|) (L η : ℝ) (hη : 0 ≤ η)
    (hb : Summable fun m => |a m| * (waveK L m)^2) :
    ∑' m, |a m| * min 1 ((waveK L m)^2 * η) ≤ η * ∑' m, |a m| * (waveK L m)^2 := by
  rw [← tsum_mul_left]
  refine (weighted_summable a ha L η hη).tsum_le_tsum (fun m => ?_) (hb.mul_left η)
  calc |a m| * min 1 ((waveK L m)^2 * η) ≤ |a m| * ((waveK L m)^2 * η) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    _ = _ := by ring

/-- `min(1, x²)` against the growth of the arctangent. -/
theorem min_le_arctan (s : ℝ) (hs : 0 < s) (m : Nat) :
    min 1 (((m:ℝ)+1)^2 * s^2) ≤
      ((m:ℝ)+1)^2 * (2 * s * (Real.arctan (s * ((m:ℝ)+1)) - Real.arctan (s * m))) := by
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have lt : s * (m:ℝ) < s * ((m:ℝ)+1) := by nlinarith
  obtain ⟨c, ⟨c0, c1⟩, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1/(1+x^2)) lt
    Real.continuous_arctan.continuousOn (fun x _ => Real.hasDerivAt_arctan x)
  have step : s * ((m:ℝ)+1) - s * m = s := by ring
  rw [step, eq_div_iff hs.ne'] at hc
  obtain ⟨X, hX⟩ : ∃ X, X = (((m:ℝ)+1) * s)^2 := ⟨_, rfl⟩
  have c00 : 0 ≤ c := (mul_nonneg hs.le hm).trans c0.le
  have cX : c^2 ≤ X := by
    rw [hX, mul_comm ((m:ℝ)+1) s]
    exact pow_le_pow_left₀ c00 c1.le 2
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have d : 1/(1+X) ≤ 1/(1+c^2) := one_div_le_one_div_of_le (by positivity) (by linarith)
  rw [← hc]
  have e : ((m:ℝ)+1)^2 * (2 * s * (1/(1+c^2) * s)) = 2 * X * (1/(1+c^2)) := by
    rw [hX]
    ring
  have e2 : ((m:ℝ)+1)^2 * s^2 = X := by
    rw [hX]
    ring
  rw [e, e2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left d (by positivity))
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  rcases le_total X 1 with h | h
  · rw [min_eq_right h]
    nlinarith
  · rw [min_eq_left h]
    linarith

/-- Coefficients of size `B / k_m²` give a sum of order `√η`. -/
theorem sum_first_order (a : Nat → ℝ) (L η B : ℝ) (hL : 0 < L) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hb : ∀ m, |a m| * (waveK L m)^2 ≤ B) :
    ∑' m, |a m| * min 1 ((waveK L m)^2 * η) ≤ B * L * Real.sqrt η := by
  have hR : 0 ≤ B * L * Real.sqrt η := by positivity
  rcases hη.eq_or_lt with h0 | hpos
  · subst h0
    simp
  obtain ⟨s, hs⟩ : ∃ s, s = Real.pi / L * Real.sqrt η := ⟨_, rfl⟩
  have s0 : 0 < s := by
    rw [hs]
    exact mul_pos (div_pos Real.pi_pos hL) (Real.sqrt_pos.mpr hpos)
  have term (m : Nat) : |a (m+1)| * min 1 ((waveK L (m+1))^2 * η) ≤
      B * (L/Real.pi)^2 * (2 * s) *
        (Real.arctan (s * ((m+1 : Nat):ℝ)) - Real.arctan (s * (m:ℝ))) := by
    have k2 : (waveK L (m+1))^2 = ((m:ℝ)+1)^2 * (Real.pi/L)^2 := by
      unfold waveK
      push_cast
      ring
    have ks : (waveK L (m+1))^2 * η = ((m:ℝ)+1)^2 * s^2 := by
      rw [k2, hs, mul_pow, Real.sq_sqrt hη]
      ring
    have h1 := min_le_arctan s s0 m
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (a (m+1)))
    have h3 := hb (m+1)
    rw [k2] at h3
    have grow : 0 ≤ 2 * s * (Real.arctan (s * ((m:ℝ)+1)) - Real.arctan (s * m)) := by
      have : Real.arctan (s * (m:ℝ)) ≤ Real.arctan (s * ((m:ℝ)+1)) :=
        Real.arctan_strictMono.monotone (by nlinarith)
      exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
    have h4 : |a (m+1)| * ((m:ℝ)+1)^2 ≤ B * (L/Real.pi)^2 := by
      have e : |a (m+1)| * ((m:ℝ)+1)^2 =
          |a (m+1)| * (((m:ℝ)+1)^2 * (Real.pi/L)^2) * (L/Real.pi)^2 := by
        have := Real.pi_pos.ne'
        field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    rw [ks]
    push_cast
    calc _ ≤ _ := h2
      _ = |a (m+1)| * ((m:ℝ)+1)^2 *
          (2 * s * (Real.arctan (s * ((m:ℝ)+1)) - Real.arctan (s * m))) := by ring
      _ ≤ B * (L/Real.pi)^2 *
          (2 * s * (Real.arctan (s * ((m:ℝ)+1)) - Real.arctan (s * m))) :=
        mul_le_mul_of_nonneg_right h4 grow
      _ = _ := by ring
  have nonneg (m : Nat) : 0 ≤ |a m| * min 1 ((waveK L m)^2 * η) :=
    mul_nonneg (abs_nonneg _) (le_min zero_le_one (by positivity))
  refine Real.tsum_le_of_sum_range_le nonneg fun N => ?_
  cases N with
  | zero => simpa using hR
  | succ N =>
    rw [Finset.sum_range_succ']
    have z : |a 0| * min 1 ((waveK L 0)^2 * η) = 0 := by simp [waveK]
    rw [z, add_zero]
    refine (Finset.sum_le_sum fun m _ => term m).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun m : Nat => Real.arctan (s * (m:ℝ)))]
    have top := Real.arctan_lt_pi_div_two (s * (N:ℝ))
    have z0 : Real.arctan (s * ((0:Nat):ℝ)) = 0 := by simp
    rw [z0, sub_zero]
    refine (mul_le_mul_of_nonneg_left top.le (by positivity)).trans (le_of_eq ?_)
    rw [hs]
    have := Real.pi_pos.ne'
    field_simp

/-- The size of a profile that enters the bounds: slopes at the ends and the second derivative. -/
noncomputable def roughness (f : ℝ → ℝ) (L B : ℝ) : ℝ := |deriv f 0| + |deriv f L| + L * B

/-- **The cosine coefficients of a `C²` profile, with an explicit constant.** -/
theorem cosCoeff_bound (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L B : ℝ) (hL : 0 < L)
    (hB : ∀ x ∈ Set.Icc 0 L, |deriv (deriv f) x| ≤ B) (m : Nat) :
    |cosCoeff f L m| * (waveK L m)^2 ≤ 2 / L * roughness f L B := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hL.le⟩)
  have R0 : 0 ≤ roughness f L B := by unfold roughness; positivity
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    have : waveK L 0 = 0 := by simp [waveK]
    rw [this]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have k0 : 0 < waveK L m := by
    unfold waveK
    positivity
  have hI : ‖∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x)‖ ≤ B * |L - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le hL.le] at hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).trans (hB x ⟨hx.1.le, hx.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hI
  have hin : |deriv f L * Real.cos (waveK L m * L) - deriv f 0 -
      ∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x)| ≤ roughness f L B := by
    have h1 := abs_sub (deriv f L * Real.cos (waveK L m * L) - deriv f 0)
      (∫ x in (0:ℝ)..L, deriv (deriv f) x * Real.cos (waveK L m * x))
    have h2 := abs_sub (deriv f L * Real.cos (waveK L m * L)) (deriv f 0)
    have h3 : |deriv f L * Real.cos (waveK L m * L)| ≤ |deriv f L| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    unfold roughness
    linarith
  unfold cosCoeff
  rw [ite_eq_right hm.ne', sub_zero, cosIntegral_parts f hf L hL m hm, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 2 / L),
    abs_of_nonneg (by positivity : 0 ≤ 1 / (waveK L m)^2)]
  have := mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 2 / L)
  refine le_trans (le_of_eq ?_) this
  field_simp

end FluxWitnessP5
