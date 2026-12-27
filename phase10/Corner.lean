import GaussPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The three corners `(π, 0)`, `(0, π)` and `(π, π)` of the frequency square.

There the response is a pure oscillation in time. Near a corner it is replaced by its limit, a Gaussian integral. All estimates are absolute, because the
Gaussian weights live at frequencies of size `1/√n`. -/
namespace FluxWitnessP10
open FluxWitnessP9b FluxWitnessP9c Filter Topology MeasureTheory

theorem sin_wave {h : ℝ} (h1 : |h| ≤ 1) (k : ℕ) : Real.sin (Real.arccos h) * wave h k = Real.sin ((k+1) * Real.arccos h) := by
  obtain ⟨l, r⟩ := abs_le.mp h1
  set w := Real.arccos h
  have hw : Real.cos w = h := Real.cos_arccos l r
  induction k using Nat.twoStepInduction with
  | zero => simp [wave]
  | one =>
    simp only [wave]; push_cast
    rw [show ((1:ℝ)+1) * w = 2 * w by ring, Real.sin_two_mul, hw]; ring
  | more k i0 i1 =>
    push_cast at i1 ⊢
    have e1 : ((k:ℝ)+2+1) * w = ((k:ℝ)+1+1) * w + w := by ring
    have e0 : ((k:ℝ)+1) * w = ((k:ℝ)+1+1) * w - w := by ring
    rw [e0, Real.sin_sub] at i0
    rw [e1, Real.sin_add]
    simp only [wave]
    rw [hw] at *
    linear_combination 2 * h * i1 - i0

/-- Away from `h = ±1` the response is bounded at all times. -/
theorem wave_fine {h s : ℝ} (h1 : |h| ≤ 1) (s0 : 0 < s) (hs : s^2 ≤ 1 - h^2) (k : ℕ) : |wave h k| ≤ 1/s := by
  have e := sin_wave h1 k
  have l : s ≤ Real.sin (Real.arccos h) := by rw [Real.sin_arccos]; exact Real.le_sqrt_of_sq_le hs
  rw [le_div_iff₀ s0, mul_comm]
  calc s * |wave h k| ≤ Real.sin (Real.arccos h) * |wave h k| := by gcongr
    _ = |Real.sin ((k+1) * Real.arccos h)| := by rw [← e, abs_mul, abs_of_pos (s0.trans_le l)]
    _ ≤ 1 := Real.abs_sin_le_one _

/-- **The oscillation at a corner.** If the average `h` approaches `cos Θ` like `L/n`, only the phase changes, by `-L / sin Θ`. -/
theorem wave_limit {Θ L : ℝ} (Θ0 : 0 < Θ) (Θ1 : Θ < Real.pi) (h : ℕ → ℝ) (h1 : ∀ k, |h k| ≤ 1)
    (hL : Tendsto (fun k : ℕ => ((k:ℝ)+1) * (h k - Real.cos Θ)) atTop (𝓝 L)) :
    Tendsto (fun k : ℕ => wave (h k) k - Real.sin ((k+1) * Θ - L / Real.sin Θ) / Real.sin Θ) atTop (𝓝 0) := by
  have s0 : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi Θ0 Θ1
  have ac : Real.arccos (Real.cos Θ) = Θ := Real.arccos_cos Θ0.le Θ1.le
  have c1 : Real.cos Θ ≠ -1 := fun e => by nlinarith [Real.sin_sq_add_cos_sq Θ]
  have c2 : Real.cos Θ ≠ 1 := fun e => by nlinarith [Real.sin_sq_add_cos_sq Θ]
  have inv : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto h atTop (𝓝 (Real.cos Θ)) := by
    have := (hL.mul inv).add_const (Real.cos Θ)
    rw [mul_zero, zero_add] at this
    refine this.congr fun k => ?_
    have : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp; ring
  have d := Real.hasDerivAt_arccos c1 c2
  have rs : √(1 - Real.cos Θ^2) = Real.sin Θ := by
    rw [← Real.sin_sq, Real.sqrt_sq s0.le]
  rw [rs] at d
  have sl : Tendsto (fun k => dslope Real.arccos (Real.cos Θ) (h k)) atTop (𝓝 (-(1 / Real.sin Θ))) := by
    have := (continuousAt_dslope_same.mpr d.differentiableAt).tendsto.comp hh
    rwa [dslope_same, d.deriv] at this
  have ph : Tendsto (fun k : ℕ => ((k:ℝ)+1) * Real.arccos (h k) - ((k+1) * Θ - L / Real.sin Θ)) atTop (𝓝 0) := by
    have := (hL.mul sl).add_const (L / Real.sin Θ)
    rw [show L * -(1 / Real.sin Θ) + L / Real.sin Θ = 0 by ring] at this
    refine this.congr fun k => ?_
    have := sub_smul_dslope Real.arccos (Real.cos Θ) (h k)
    rw [smul_eq_mul, ac] at this
    linear_combination ((k:ℝ)+1) * this
  have si : Tendsto (fun k => Real.sin (Real.arccos (h k))) atTop (𝓝 (Real.sin Θ)) := by
    have := (Real.continuous_sin.comp Real.continuous_arccos).tendsto (Real.cos Θ) |>.comp hh
    simpa [Function.comp_def, ac] using this
  have t1 : Tendsto (fun k : ℕ => (Real.sin (((k:ℝ)+1) * Real.arccos (h k)) - Real.sin ((k+1) * Θ - L / Real.sin Θ)) *
      (Real.sin (Real.arccos (h k)))⁻¹) atTop (𝓝 0) := by
    have z : Tendsto (fun k : ℕ => Real.sin (((k:ℝ)+1) * Real.arccos (h k)) - Real.sin ((k+1) * Θ - L / Real.sin Θ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) (by simpa using ph.abs)
      rw [Real.norm_eq_abs]; exact Real.abs_sin_sub_sin_le _ _
    simpa using z.mul (si.inv₀ s0.ne')
  have t2 : Tendsto (fun k : ℕ => Real.sin ((k+1) * Θ - L / Real.sin Θ) * ((Real.sin (Real.arccos (h k)))⁻¹ - (Real.sin Θ)⁻¹)) atTop (𝓝 0) := by
    have z := (si.inv₀ s0.ne').sub_const (Real.sin Θ)⁻¹
    rw [sub_self] at z
    refine squeeze_zero_norm (fun k => ?_) (by simpa using z.abs)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  have t := t1.add t2
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [si.eventually (lt_mem_nhds s0)] with k hk
  have e := sin_wave (h1 k) k
  have : wave (h k) k = Real.sin ((k+1) * Real.arccos (h k)) * (Real.sin (Real.arccos (h k)))⁻¹ := by
    rw [← e]; field_simp
  rw [this]; ring

theorem inv_limit : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- One direction: `n a (1 - cos (t/√(a n)))` is `t²/2` up to `1/n`. -/
theorem flat_rate {a : ℝ} (a0 : 0 < a) (t : ℝ) :
    ∀ᶠ k : ℕ in atTop, |((k:ℝ)+1) * (a * (1 - Real.cos (t / √(a * (k+1))))) - t^2/2| ≤ t^4/a * (1/((k:ℝ)+1)) := by
  have ev : ∀ᶠ k : ℕ in atTop, t^2/a * (1/((k:ℝ)+1)) ≤ 1 := by
    have := (inv_limit.const_mul (t^2/a)).eventually (gt_mem_nhds (show t^2/a * 0 < 1 by simp))
    exact this.mono fun _ h => h.le
  filter_upwards [ev] with k hk
  have n0 : 0 < (k:ℝ)+1 := by positivity
  set x := t / √(a * (k+1)) with hx
  have x2 : x^2 = t^2/a * (1/((k:ℝ)+1)) := by rw [hx, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have xa : |x| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one, x2]; exact hk
  have cb := Real.cos_bound xa
  have x4 : |x|^4 = (t^2/a * (1/((k:ℝ)+1)))^2 := by rw [← x2, show |x|^4 = (|x|^2)^2 by ring, sq_abs]
  rw [x4] at cb
  have e : ((k:ℝ)+1) * (a * (1 - Real.cos x)) - t^2/2 = -(((k:ℝ)+1) * a) * (Real.cos x - (1 - x^2/2)) := by
    rw [x2]; field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc _ ≤ ((k:ℝ)+1) * a * ((t^2/a * (1/((k:ℝ)+1)))^2 * (5/96)) := by gcongr
    _ = t^4/a * (1/((k:ℝ)+1)) * (5/96) := by field_simp
    _ ≤ _ := by
      have : 0 ≤ t^4/a * (1/((k:ℝ)+1)) := by positivity
      linarith

theorem flat {a : ℝ} (a0 : 0 < a) (t : ℝ) :
    Tendsto (fun k : ℕ => ((k:ℝ)+1) * (a * (1 - Real.cos (t / √(a * (k+1)))))) atTop (𝓝 (t^2/2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm' (flat_rate a0 t) (by simpa using inv_limit.const_mul (t^4/a))

theorem flat_bound {a : ℝ} (a0 : 0 < a) (t : ℝ) (k : ℕ) : 0 ≤ a * (1 - Real.cos (t / √(a * (k+1)))) ∧
    ((k:ℝ)+1) * (a * (1 - Real.cos (t / √(a * (k+1))))) ≤ t^2/2 := by
  have n0 : 0 < (k:ℝ)+1 := by positivity
  refine ⟨mul_nonneg a0.le (by linarith [Real.cos_le_one (t / √(a * (k+1)))]), ?_⟩
  have h := half_cos' (t / √(a * (k+1)))
  rw [div_pow, Real.sq_sqrt (by positivity)] at h
  calc _ ≤ ((k:ℝ)+1) * (a * (t^2 / (a * (k+1)) / 2)) := by gcongr
    _ = _ := by field_simp
where half_cos' (t : ℝ) : 1 - Real.cos t ≤ t^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

/-- What a corner looks like: the average is `cos Θ` plus or minus the two flat terms. -/
structure IsCorner (a b α β Θ σ τ : ℝ) : Prop where
  pos : 0 < Θ
  lt : Θ < Real.pi
  sσ : σ = 1 ∨ σ = -1
  sτ : τ = 1 ∨ τ = -1
  form : ∀ x y, symbol a b (x+α) (y+β) = Real.cos Θ + (σ * (a * (1 - Real.cos x)) + τ * (b * (1 - Real.cos y)))

theorem symbol_small {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a + b ≤ 1) (u v : ℝ) : |symbol a b u v| ≤ 1 := by
  have cu := abs_le.mp (Real.abs_cos_le_one u)
  have cv := abs_le.mp (Real.abs_cos_le_one v)
  rw [abs_le, symbol]
  constructor <;> nlinarith [mul_nonneg a0.le (show 0 ≤ 1 + Real.cos u by linarith), mul_nonneg b0.le (show 0 ≤ 1 + Real.cos v by linarith),
    mul_nonneg a0.le (show 0 ≤ 1 - Real.cos u by linarith), mul_nonneg b0.le (show 0 ≤ 1 - Real.cos v by linarith)]

variable {a b α β Θ σ τ : ℝ}

theorem corner_limit (a0 : 0 < a) (b0 : 0 < b) (ab : a + b ≤ 1) (H : IsCorner a b α β Θ σ τ) (x y : ℝ) :
    Tendsto (fun k : ℕ => wave (symbol a b (x / √(a * (k+1)) + α) (y / √(b * (k+1)) + β)) k -
      Real.sin ((k+1) * Θ - (σ * (x^2/2) + τ * (y^2/2)) / Real.sin Θ) / Real.sin Θ) atTop (𝓝 0) := by
  refine wave_limit H.pos H.lt _ (fun k => symbol_small a0 b0 ab _ _) ?_
  refine (((flat a0 x).const_mul σ).add ((flat b0 y).const_mul τ)).congr fun k => ?_
  rw [H.form]; ring

theorem corner_bound (a0 : 0 < a) (b0 : 0 < b) (ab : a + b ≤ 1) (H : IsCorner a b α β Θ σ τ) (x y : ℝ) (k : ℕ) :
    |wave (symbol a b (x / √(a * (k+1)) + α) (y / √(b * (k+1)) + β)) k| ≤ 2 / Real.sin Θ + 2 * (x^2 + y^2) / Real.sin Θ^2 := by
  have s0 : 0 < Real.sin Θ := Real.sin_pos_of_pos_of_lt_pi H.pos H.lt
  have n0 : 0 < (k:ℝ)+1 := by positivity
  set h := symbol a b (x / √(a * (k+1)) + α) (y / √(b * (k+1)) + β) with hh
  have h1 : |h| ≤ 1 := symbol_small a0 b0 ab _ _
  obtain ⟨p0, p1⟩ := flat_bound a0 x k
  obtain ⟨q0, q1⟩ := flat_bound b0 y k
  have hd : ((k:ℝ)+1) * |h - Real.cos Θ| ≤ (x^2+y^2)/2 := by
    have : |h - Real.cos Θ| ≤ a * (1 - Real.cos (x / √(a * (k+1)))) + b * (1 - Real.cos (y / √(b * (k+1)))) := by
      rw [hh, H.form, add_sub_cancel_left, abs_le]
      rcases H.sσ with e | e <;> rcases H.sτ with f | f <;> rw [e, f] <;> constructor <;> linarith
    nlinarith
  have c1 := Real.abs_cos_le_one Θ
  have sq := Real.sin_sq_add_cos_sq Θ
  by_cases g : |h - Real.cos Θ| ≤ Real.sin Θ^2/4
  · have : (Real.sin Θ/2)^2 ≤ 1 - h^2 := by
      have e : |(h - Real.cos Θ) * (h + Real.cos Θ)| ≤ Real.sin Θ^2/4 * 2 := by
        rw [abs_mul]
        exact mul_le_mul g ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
      nlinarith [(abs_le.mp e).2, sq_nonneg (Real.sin Θ)]
    have := wave_fine h1 (half_pos s0) this k
    have e : 1/(Real.sin Θ/2) = 2 / Real.sin Θ := by field_simp
    rw [e] at this
    have : 0 ≤ 2 * (x^2+y^2) / Real.sin Θ^2 := by positivity
    linarith
  · push Not at g
    have := wave_bound h1 k
    have l : (k:ℝ)+1 ≤ 2 * (x^2+y^2) / Real.sin Θ^2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left g n0]
    have : 0 ≤ 2 / Real.sin Θ := by positivity
    linarith
end FluxWitnessP10
