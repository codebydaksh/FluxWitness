import CornerSum
import Classification

/-! **A negative value at every late step.**

Two active directions with `a i + a j < 1` are enough, whatever the other weights are. The response is added up against a weight that is never negative.
The weight follows the oscillations of two corners, and its first harmonic is `9/8` times as large as the one of a pure wave with the same bound. So
the two corners together take away `9/8` of what the slow waves give, at every late time, and the sum is negative. -/
namespace FluxWitnessP10
open FluxWitnessP9b FluxWitnessP9c Finset Filter Topology Complex

/-- The harmonics that are used. -/
def harm : Finset ℤ := {1, -1, 3, -3}

theorem harm_sum {M : Type*} [AddCommMonoid M] (f : ℤ → M) : ∑ m ∈ harm, f m = f 1 + (f (-1) + (f 3 + f (-3))) := by
  rw [harm, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]

/-- An odd wave between `-1` and `1` with first harmonic `9/8`. -/
noncomputable def oddWave (u : ℝ) : ℝ := (3 * Real.sin u - Real.sin u^3)/2
/-- An even wave between `-1` and `1` with first harmonic `9/8`. -/
noncomputable def evenWave (u : ℝ) : ℝ := (3 * Real.cos u - Real.cos u^3)/2

theorem cubic_bound {s : ℝ} (h : |s| ≤ 1) : |(3 * s - s^3)/2| ≤ 1 := by
  obtain ⟨l, r⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1+s)) (show 0 ≤ 2 - s by linarith)]
  · nlinarith [mul_nonneg (sq_nonneg (1-s)) (show 0 ≤ 2 + s by linarith)]

theorem oddWave_bound (u : ℝ) : |oddWave u| ≤ 1 := cubic_bound (Real.abs_sin_le_one u)
theorem evenWave_bound (u : ℝ) : |evenWave u| ≤ 1 := cubic_bound (Real.abs_cos_le_one u)

noncomputable def oddCoef (m : ℤ) : ℂ := if m = 1 then -(9/16)*I else if m = -1 then 9/16*I else if m = 3 then -(1/16)*I else 1/16*I
noncomputable def evenCoef (m : ℤ) : ℂ := if m = 1 ∨ m = -1 then 9/16 else -(1/16)

theorem turn_eq (m : ℤ) (u : ℝ) : cexp ((m * u : ℝ) * I) = Real.cos (m*u) + Real.sin (m*u) * I := by
  rw [exp_mul_I, ofReal_cos, ofReal_sin]

theorem odd_sum (u : ℝ) : (oddWave u : ℂ) = ∑ m ∈ harm, oddCoef m * cexp ((m * u : ℝ) * I) := by
  have s3 := Real.sin_three_mul u
  have i2 : (I:ℂ)^2 = -1 := I_sq
  rw [harm_sum]
  simp only [turn_eq]
  have e1 : ((1:ℤ):ℝ) * u = u := by simp
  have e2 : ((-1:ℤ):ℝ) * u = -u := by simp
  have e3 : ((3:ℤ):ℝ) * u = 3*u := by simp
  have e4 : ((-3:ℤ):ℝ) * u = -(3*u) := by simp
  rw [e1, e2, e3, e4, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, s3, oddWave]
  simp only [oddCoef]
  norm_num
  linear_combination (3/2 * Complex.sin u - Complex.sin u^3/2) * i2

theorem even_sum (u : ℝ) : (evenWave u : ℂ) = ∑ m ∈ harm, evenCoef m * cexp ((m * u : ℝ) * I) := by
  have c3 := Real.cos_three_mul u
  rw [harm_sum]
  simp only [turn_eq]
  have e1 : ((1:ℤ):ℝ) * u = u := by simp
  have e2 : ((-1:ℤ):ℝ) * u = -u := by simp
  have e3 : ((3:ℤ):ℝ) * u = 3*u := by simp
  have e4 : ((-3:ℤ):ℝ) * u = -(3*u) := by simp
  rw [e1, e2, e3, e4, Real.cos_neg, Real.sin_neg, Real.cos_neg, Real.sin_neg, c3, evenWave]
  simp only [evenCoef]
  norm_num
  ring

theorem oddCoef_norm (m : ℤ) : ‖oddCoef m‖ ≤ 9/16 := by
  rw [oddCoef]; split_ifs <;> norm_num
theorem evenCoef_norm (m : ℤ) : ‖evenCoef m‖ ≤ 9/16 := by
  rw [evenCoef]; split_ifs <;> norm_num

/-- The exponent of a Gaussian whose phase turns with `t`. -/
noncomputable def turned (ε t : ℝ) : ℂ := (ε:ℂ) - ((t/2 : ℝ) : ℂ) * I

variable {ε s t : ℝ}

theorem turned_re (ε t : ℝ) : (turned ε t).re = ε := by simp [turned]
theorem turned_im (ε t : ℝ) : (turned ε t).im = -(t/2) := by simp [turned]
theorem turned_conj (ε t : ℝ) : starRingEnd ℂ (turned ε t) = turned ε (-t) := by
  rw [turned, map_sub, map_mul, conj_ofReal, conj_ofReal, conj_I, turned]; push_cast; ring
theorem turned_exp (ε t q : ℝ) : cexp (-turned ε t * q) = cexp (-(ε:ℂ) * q) * cexp ((t * (q/2) : ℝ) * I) := by
  rw [← Complex.exp_add]; congr 1; rw [turned]; push_cast; ring

/-- The half that does not decay for small `ε`. -/
noncomputable def loud (ε s : ℝ) : ℂ := half (turned ε s) (-(1/(2*s)))

theorem loud_sq (ε0 : 0 < ε) (s0 : 0 < s) : loud ε s ^ 2 = (s/(2*ε) : ℝ) * I := by
  have hs : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr s0.ne'
  have he : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr ε0.ne'
  have i2 : (I:ℂ)^2 = -1 := I_sq
  have e : 1 + 4*((-(1/(2*s)) : ℝ):ℂ)*I*turned ε s = -(2*ε/s)*I := by
    rw [turned]; push_cast; field_simp; linear_combination 4*(s:ℂ) * i2
  rw [loud, half_sq (by rw [turned_re]; exact ε0), e]
  push_cast
  field_simp
  linear_combination -i2

theorem loud_conj (ε0 : 0 < ε) (s : ℝ) : half (turned ε (-s)) (1/(2*s)) = starRingEnd ℂ (loud ε s) := by
  rw [loud, ← half_conj (by rw [turned_re]; exact ε0), turned_conj, neg_neg]

theorem loud_mul (ε0 : 0 < ε) (s0 : 0 < s) : loud ε s * starRingEnd ℂ (loud ε s) = (s/(2*ε) : ℝ) := by
  rw [mul_conj]; congr 1
  rw [normSq_eq_norm_sq, ← norm_pow, loud_sq ε0 s0, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem quiet (ε0 : 0 < ε) {t κ : ℝ} (h : 1 ≤ |1 + 2*κ*t|) : ‖half (turned ε t) κ‖ ≤ 1 := by
  refine half_le_one (by rw [turned_re]; exact ε0) ?_
  rw [turned_im, show 1 - 4*κ*-(t/2) = 1 + 2*κ*t by ring]; exact h

theorem corner_norm {Θ σ τ : ℝ} (s0 : 0 < Real.sin Θ) (c d : ℂ) (k : ℕ) : ‖corner Θ σ τ c d k‖ ≤
    (‖half c (σ/(2 * Real.sin Θ))‖ * ‖half d (τ/(2 * Real.sin Θ))‖ + ‖half c (-(σ/(2 * Real.sin Θ)))‖ * ‖half d (-(τ/(2 * Real.sin Θ)))‖) / (2 * Real.sin Θ) := by
  have n1 (x : ℝ) : ‖cexp (x * I)‖ = 1 := norm_exp_ofReal_mul_I x
  rw [corner, norm_div, norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_pos s0]
  norm_num only [mul_one, Complex.norm_ofNat]
  gcongr
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, norm_mul, n1, ← ofReal_neg, n1, one_mul, one_mul]

/-- What a corner takes away, times `2 ε`. -/
noncomputable def taken (m : ℤ) : ℂ := if m = 1 ∨ m = -1 then 9/32 else 0

theorem harm_cases {P : ℤ → Prop} (h1 : P 1) (h2 : P (-1)) (h3 : P 3) (h4 : P (-3)) : ∀ m ∈ harm, P m := by
  intro m hm
  simp only [harm, mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> assumption

theorem small_term (s0 : 0 < s) {c h : ℂ} (hc : ‖c‖ ≤ 1) (h1 : ‖h‖ ≤ 1) (u : ℝ) : ‖c * cexp (u * I) * h / s‖ ≤ 1/s := by
  rw [norm_div, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs, abs_of_pos s0, mul_one]
  gcongr
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans h1

section corners
variable {Θ : ℝ} (s0 : 0 < Real.sin Θ) (ε0 : 0 < ε)
include s0 ε0

theorem at_first (k : ℕ) : ∀ m ∈ harm, ‖-oddCoef m * cexp ((m * (((k:ℝ)+1) * Θ) : ℝ) * I) *
    corner Θ 1 (-1) (turned ε (m * Real.sin Θ)) (turned ε (-(m * Real.sin Θ))) k + taken m / (2*ε)‖ ≤ 1 / Real.sin Θ := by
  have T {c h : ℂ} := small_term s0 (c := c) (h := h)
  set s := Real.sin Θ with hs
  have sc : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr s0.ne'
  have ec : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr ε0.ne'
  have i2 : (I:ℂ)^2 = -1 := I_sq
  set φ := ((k:ℝ)+1) * Θ with hφ
  have x : cexp (φ * I) * cexp (-φ * I) = 1 := by rw [← Complex.exp_add]; simp
  have L := loud_mul ε0 s0
  have z := loud_conj ε0 s
  have c9 : ‖(9/32 : ℂ)‖ ≤ 1 := by norm_num
  have big (m : ℤ) (hm : ¬ (m = 1 ∨ m = -1)) (h1 : 1 ≤ |1 + (m:ℝ)|) (h2 : 1 ≤ |1 - (m:ℝ)|) :
      ‖-oddCoef m * cexp ((m * φ : ℝ) * I) * corner Θ 1 (-1) (turned ε (m * s)) (turned ε (-(m * s))) k + taken m / (2*ε)‖ ≤ 1 / s := by
    rw [taken, ite_eq_right hm, zero_div, add_zero, norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_neg, mul_one]
    have c := corner_norm (Θ := Θ) (σ := 1) (τ := -1) s0 (turned ε (m*s)) (turned ε (-(m*s))) k
    rw [← hs] at c
    have q1 : ‖half (turned ε (m*s)) (1/(2*s))‖ ≤ 1 := quiet ε0 (by convert h1 using 2; field_simp)
    have q2 : ‖half (turned ε (-(m*s))) (-1/(2*s))‖ ≤ 1 := quiet ε0 (by convert h1 using 2; field_simp)
    have q3 : ‖half (turned ε (m*s)) (-(1/(2*s)))‖ ≤ 1 := quiet ε0 (by convert h2 using 2; field_simp; ring)
    have q4 : ‖half (turned ε (-(m*s))) (-(-1/(2*s)))‖ ≤ 1 := quiet ε0 (by convert h2 using 2; field_simp; ring)
    have c' : ‖corner Θ 1 (-1) (turned ε (m*s)) (turned ε (-(m*s))) k‖ ≤ 1/s := by
      refine c.trans ?_
      calc _ ≤ (1 * 1 + 1 * 1) / (2*s) := by gcongr
        _ = 1/s := by field_simp; norm_num
    calc _ ≤ 9/16 * (1/s) := by gcongr; exact oddCoef_norm m
      _ ≤ 1/s := by have : 0 < 1/s := by positivity
                    linarith
  refine harm_cases ?_ ?_ (big 3 (by decide) (by norm_num) (by norm_num)) (big (-3) (by decide) (by norm_num) (by norm_num))
  · set h1 := half (turned ε s) (1/(2*s)) with hh1
    set h2 := half (turned ε (-s)) (-1/(2*s)) with hh2
    have q1 : ‖h1‖ ≤ 1 := quiet ε0 (by rw [show 1 + 2*(1/(2*s))*s = 2 by field_simp; norm_num]; norm_num)
    have q2 : ‖h2‖ ≤ 1 := quiet ε0 (by rw [show 1 + 2*(-1/(2*s))*(-s) = 2 by field_simp; norm_num]; norm_num)
    have q : ‖h1 * h2‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) q1).trans q2
    convert T c9 q (2*φ) using 2
    have y : cexp ((2*φ : ℝ) * I) = cexp (φ * I) * cexp (φ * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [corner, taken, oddCoef, Int.cast_one, one_mul, true_or, ite_true, ← hs, ← hφ, ← hh1, ← hh2]
    rw [show -(-1/(2*s)) = 1/(2*s) by ring, z, show half (turned ε s) (-(1/(2*s))) = loud ε s from rfl, L, y]
    generalize cexp (φ * I) = X, cexp (-φ * I) = Y at x
    push_cast
    field_simp
    linear_combination (-(32 * s:ℂ)) * x
  · set g1 := half (turned ε (-s)) (-(1/(2*s))) with hg1
    set g2 := half (turned ε s) (1/(2*s)) with hg2
    have q1 : ‖g1‖ ≤ 1 := quiet ε0 (by rw [show 1 + 2*(-(1/(2*s)))*(-s) = 2 by field_simp; norm_num]; norm_num)
    have q2 : ‖g2‖ ≤ 1 := quiet ε0 (by rw [show 1 + 2*(1/(2*s))*s = 2 by field_simp; norm_num]; norm_num)
    have q : ‖g1 * g2‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) q1).trans q2
    convert T c9 q (-(2*φ)) using 2
    have y : cexp ((-(2*φ) : ℝ) * I) = cexp (-φ * I) * cexp (-φ * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have y' : cexp ((-1 * φ : ℝ) * I) = cexp (-φ * I) := by congr 1; push_cast; ring
    have o : oddCoef (-1) = 9/16*I := by simp [oddCoef]
    simp only [corner, taken, o, Int.cast_neg, Int.cast_one, or_true, ite_true, ← hs, ← hφ]
    rw [show -1 * s = -s by ring, neg_neg, ← hg1, show -(-1/(2*s)) = 1/(2*s) by ring, ← hg2, z,
      show half (turned ε s) (-1/(2*s)) = loud ε s by rw [loud]; congr 1; ring, mul_comm (starRingEnd ℂ _), L, y, y']
    generalize cexp (φ * I) = X, cexp (-φ * I) = Y at x
    push_cast
    field_simp
    linear_combination (-(32 * s:ℂ)) * x

theorem at_both (k : ℕ) : ∀ m ∈ harm, ‖evenCoef m * cexp ((m * (((k:ℝ)+1) * Θ) : ℝ) * I) *
    corner Θ 1 1 (turned ε (m * Real.sin Θ)) (turned ε (m * Real.sin Θ)) k + taken m / (2*ε)‖ ≤ 1 / Real.sin Θ := by
  have T {c h : ℂ} := small_term s0 (c := c) (h := h)
  set s := Real.sin Θ with hs
  have sc : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr s0.ne'
  have ec : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr ε0.ne'
  have i2 : (I:ℂ)^2 = -1 := I_sq
  set φ := ((k:ℝ)+1) * Θ with hφ
  have x : cexp (φ * I) * cexp (-φ * I) = 1 := by rw [← Complex.exp_add]; simp
  have L := loud_sq ε0 s0
  have z := loud_conj ε0 s
  have big (m : ℤ) (hm : ¬ (m = 1 ∨ m = -1)) (h1 : 1 ≤ |1 + (m:ℝ)|) (h2 : 1 ≤ |1 - (m:ℝ)|) :
      ‖evenCoef m * cexp ((m * φ : ℝ) * I) * corner Θ 1 1 (turned ε (m * s)) (turned ε (m * s)) k + taken m / (2*ε)‖ ≤ 1 / s := by
    rw [taken, ite_eq_right hm, zero_div, add_zero, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one]
    have c := corner_norm (Θ := Θ) (σ := 1) (τ := 1) s0 (turned ε (m*s)) (turned ε (m*s)) k
    rw [← hs] at c
    have q1 : ‖half (turned ε (m*s)) (1/(2*s))‖ ≤ 1 := quiet ε0 (by convert h1 using 2; field_simp)
    have q3 : ‖half (turned ε (m*s)) (-(1/(2*s)))‖ ≤ 1 := quiet ε0 (by convert h2 using 2; field_simp; ring)
    have c' : ‖corner Θ 1 1 (turned ε (m*s)) (turned ε (m*s)) k‖ ≤ 1/s := by
      refine c.trans ?_
      calc _ ≤ (1 * 1 + 1 * 1) / (2*s) := by gcongr
        _ = 1/s := by field_simp; norm_num
    calc _ ≤ 9/16 * (1/s) := by gcongr; exact evenCoef_norm m
      _ ≤ 1/s := by have : 0 < 1/s := by positivity
                    linarith
  refine harm_cases ?_ ?_ (big 3 (by decide) (by norm_num) (by norm_num)) (big (-3) (by decide) (by norm_num) (by norm_num))
  · set h1 := half (turned ε s) (1/(2*s)) with hh1
    have q1 : ‖h1‖ ≤ 1 := quiet ε0 (by rw [show 1 + 2*(1/(2*s))*s = 2 by field_simp; norm_num]; norm_num)
    have q : ‖h1 * h1‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) q1).trans q1
    convert T (c := -(9/32) * I) (by norm_num) q (2*φ) using 2
    have y : cexp ((2*φ : ℝ) * I) = cexp (φ * I) * cexp (φ * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [corner, taken, evenCoef, Int.cast_one, one_mul, true_or, ite_true, ← hs, ← hφ, ← hh1]
    rw [show half (turned ε s) (-(1/(2*s))) = loud ε s from rfl, ← sq (loud ε s), L, y]
    generalize cexp (φ * I) = X, cexp (-φ * I) = Y at x
    push_cast
    field_simp
    linear_combination (-(32 * s:ℂ) * I) * x + 64 * X^2 * h1^2 * ε * i2
  · set g1 := half (turned ε (-s)) (-(1/(2*s))) with hg1
    have q1 : ‖g1‖ ≤ 1 := quiet ε0 (by rw [show 1 + 2*(-(1/(2*s)))*(-s) = 2 by field_simp; norm_num]; norm_num)
    have q : ‖g1 * g1‖ ≤ 1 := by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) q1).trans q1
    convert T (c := 9/32 * I) (by norm_num) q (-(2*φ)) using 2
    have y : cexp ((-(2*φ) : ℝ) * I) = cexp (-φ * I) * cexp (-φ * I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    have y' : cexp ((-1 * φ : ℝ) * I) = cexp (-φ * I) := by congr 1; push_cast; ring
    simp only [corner, taken, evenCoef, Int.cast_neg, Int.cast_one, or_true, ite_true, ← hs, ← hφ]
    rw [show -1 * s = -s by ring, ← hg1, z, ← map_mul, ← sq (loud ε s), L, map_mul, conj_ofReal, conj_I, y, y']
    generalize cexp (φ * I) = X, cexp (-φ * I) = Y at x
    push_cast
    field_simp
    linear_combination (-(32 * s:ℂ) * I) * x - 64 * Y^2 * g1^2 * ε * i2
end corners

/-- Two halves that cannot both be loud. -/
theorem not_both (ε0 : 0 < ε) (s0 : 0 < s) {δ t u κ : ℝ} (δ0 : 0 < δ) (hκ : κ = 1/(2*s) ∨ κ = -(1/(2*s))) (h : 2*δ ≤ |t + u|) :
    ‖half (turned ε t) κ‖ * ‖half (turned ε u) (-κ)‖ ≤ s / (√(2*δ) * √ε) := by
  have n1 := half_norm (c := turned ε t) (by rw [turned_re]; exact ε0) κ
  have n2 := half_norm (c := turned ε u) (by rw [turned_re]; exact ε0) (-κ)
  have r1 := (abs_re_le_norm _).trans_eq' (congrArg abs (mu_re (turned ε t) κ))
  have r2 := (abs_re_le_norm _).trans_eq' (congrArg abs (mu_re (turned ε u) (-κ)))
  have i1 := (abs_im_le_norm _).trans_eq' (congrArg abs (mu_im (turned ε t) κ))
  have i2 := (abs_im_le_norm _).trans_eq' (congrArg abs (mu_im (turned ε u) (-κ)))
  rw [turned_im] at r1 r2
  rw [turned_re] at i1 i2
  have ka : |κ| = 1/(2*s) := by rcases hκ with h | h <;> rw [h] <;> [skip; rw [abs_neg]] <;> exact abs_of_pos (by positivity)
  set N1 := ‖1 + 4*κ*I*turned ε t‖
  set N2 := ‖1 + 4*((-κ:ℝ):ℂ)*I*turned ε u‖
  set x := ‖half (turned ε t) κ‖
  set y := ‖half (turned ε u) (-κ)‖
  have x0 : 0 ≤ x := norm_nonneg _
  have y0 : 0 ≤ y := norm_nonneg _
  have b1 : 2*ε/s ≤ N1 := by
    refine le_trans (le_of_eq ?_) i1
    rw [abs_mul, abs_mul, ka, abs_of_pos ε0]; norm_num; field_simp; norm_num
  have b2 : 2*ε/s ≤ N2 := by
    refine le_trans (le_of_eq ?_) i2
    rw [abs_mul, abs_mul, abs_neg, ka, abs_of_pos ε0]; norm_num; field_simp; norm_num
  have sum : 2*(δ/s) ≤ N1 + N2 := by
    calc 2*(δ/s) = 2*(1/(2*s))*(2*δ) := by field_simp
      _ ≤ 2*(1/(2*s))*|t+u| := by gcongr
      _ = |(1 - 4*κ*-(t/2)) - (1 - 4*-κ*-(u/2))| := by
          rw [show (1 - 4*κ*-(t/2)) - (1 - 4*-κ*-(u/2)) = 2*κ*(t+u) by ring, abs_mul, abs_mul, ka]; norm_num
      _ ≤ _ := (abs_sub _ _).trans (add_le_add r1 r2)
  have pr : 2*ε/s * (δ/s) ≤ N1 * N2 := by
    have e0 : 0 < 2*ε/s := by positivity
    have d0 : 0 < δ/s := by positivity
    rcases le_total (δ/s) N1 with h | h
    · rw [mul_comm]; gcongr
    · have : δ/s ≤ N2 := by linarith
      gcongr
  have q : (x*y)^2 * (N1*N2) = 1 := by rw [show (x*y)^2 * (N1*N2) = (x^2*N1) * (y^2*N2) by ring, n1, n2, one_mul]
  have rr : 0 < √(2*δ) * √ε := by positivity
  rw [le_div_iff₀ rr]
  refine abs_le_of_sq_le_sq' ?_ s0.le |>.2
  rw [mul_pow, mul_pow √(2*δ), Real.sq_sqrt (by positivity), Real.sq_sqrt ε0.le]
  have : (x*y)^2 * (2*ε/s * (δ/s)) ≤ 1 := by rw [← q]; gcongr
  have e : (x*y)^2 * (2*δ*ε) = (x*y)^2 * (2*ε/s * (δ/s)) * s^2 := by field_simp
  rw [e]
  nlinarith [sq_nonneg s]

/-- The third corner is of smaller order. -/
theorem at_second {Θ A C : ℝ} (s0 : 0 < Real.sin Θ) (ε0 : 0 < ε) (C0 : 0 < Real.sin C) (k : ℕ) (m l : ℤ) (hl : l ∈ harm) :
    ‖corner Θ (-1) 1 (turned ε (m * Real.sin A + l * Real.sin C)) (turned ε (-(m * Real.sin A) + l * Real.sin C)) k‖ ≤ 1 / (√(2*Real.sin C) * √ε) := by
  refine (corner_norm s0 _ _ k).trans ?_
  have l1 : (1:ℝ) ≤ |(l:ℝ)| := by
    have : l ≠ 0 := by rintro rfl; revert hl; decide
    exact_mod_cast Int.one_le_abs this
  have h : 2 * Real.sin C ≤ |(m * Real.sin A + l * Real.sin C) + (-(m * Real.sin A) + l * Real.sin C)| := by
    rw [show (m * Real.sin A + l * Real.sin C) + (-(m * Real.sin A) + l * Real.sin C) = l * (2 * Real.sin C) by ring, abs_mul,
      abs_of_pos (show 0 < 2 * Real.sin C by positivity)]
    nlinarith
  have b1 := not_both ε0 s0 C0 (Or.inr rfl) h
  have b2 := not_both ε0 s0 C0 (Or.inl rfl) h
  rw [neg_neg] at b1
  rw [neg_div, neg_neg]
  rw [div_le_iff₀ (by positivity)]
  refine (add_le_add b1 b2).trans (le_of_eq ?_)
  field_simp; norm_num

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem cos_int_sq (z : ℤ) : Real.cos (z * Real.pi) * Real.cos (z * Real.pi) = 1 := by
  have := Real.sin_sq_add_cos_sq (z * Real.pi)
  rw [Real.sin_int_mul_pi] at this
  linarith

/-- The weight. It is never negative. -/
noncomputable def lens (ε s t φ ψ p q : ℝ) (y z : ℤ) : ℝ :=
  Real.exp (-ε * p) * Real.exp (-ε * q) * ((1 - Real.cos (y * Real.pi) * oddWave (φ + s * (p/2) - s * (q/2))) *
    (1 + Real.cos (y * Real.pi) * Real.cos (z * Real.pi) * evenWave (ψ + t * (p/2) + t * (q/2))))

theorem lens_nonneg (ε s t φ ψ p q : ℝ) (y z : ℤ) : 0 ≤ lens ε s t φ ψ p q y z := by
  have a := (abs_mul _ _).trans_le (mul_le_one' (Real.abs_cos_le_one (y * Real.pi)) (oddWave_bound (φ + s * (p/2) - s * (q/2))))
  have b := (abs_mul _ _).trans_le (mul_le_one' ((abs_mul _ _).trans_le (mul_le_one' (Real.abs_cos_le_one (y * Real.pi)) (Real.abs_cos_le_one (z * Real.pi))))
    (evenWave_bound (ψ + t * (p/2) + t * (q/2))))
  have a' := (abs_le.mp a).2
  have b' := (abs_le.mp b).1
  rw [lens]
  refine mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
where mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x| * |y| ≤ 1 := (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy

/-- The weight as a sum of turned Gaussians, one group for each corner. -/
theorem lens_eq (ε s t φ ψ p q : ℝ) (y z : ℤ) : (lens ε s t φ ψ p q y z : ℂ) =
    (Real.cos (y * 0) * cexp (-(ε:ℂ) * p)) * (Real.cos (z * 0) * cexp (-(ε:ℂ) * q)) +
    ∑ m ∈ harm, -oddCoef m * cexp ((m * φ : ℝ) * I) *
      ((Real.cos (y * Real.pi) * cexp (-turned ε (m*s) * p)) * (Real.cos (z * 0) * cexp (-turned ε (-(m*s)) * q))) +
    ∑ l ∈ harm, evenCoef l * cexp ((l * ψ : ℝ) * I) *
      ((Real.cos (y * Real.pi) * cexp (-turned ε (l*t) * p)) * (Real.cos (z * Real.pi) * cexp (-turned ε (l*t) * q))) +
    ∑ m ∈ harm, ∑ l ∈ harm, -oddCoef m * evenCoef l * cexp ((m * φ + l * ψ : ℝ) * I) *
      ((Real.cos (y * 0) * cexp (-turned ε (m*s + l*t) * p)) * (Real.cos (z * Real.pi) * cexp (-turned ε (-(m*s) + l*t) * q))) := by
  have S := cos_int_sq y
  rw [lens]
  generalize Real.cos (y * Real.pi) = Y at S ⊢
  generalize Real.cos (z * Real.pi) = Z
  have SC : (Y:ℂ) * Y = 1 := by exact_mod_cast S
  have o (m : ℤ) : cexp ((m * (φ + s * (p/2) - s * (q/2)) : ℝ) * I) = cexp ((m * φ : ℝ) * I) * cexp ((m*s * (p/2) : ℝ) * I) * cexp ((-(m*s) * (q/2) : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have e (l : ℤ) : cexp ((l * (ψ + t * (p/2) + t * (q/2)) : ℝ) * I) = cexp ((l * ψ : ℝ) * I) * cexp ((l*t * (p/2) : ℝ) * I) * cexp ((l*t * (q/2) : ℝ) * I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have b1 (m l : ℤ) : cexp (((m*s + l*t) * (p/2) : ℝ) * I) = cexp ((m*s * (p/2) : ℝ) * I) * cexp ((l*t * (p/2) : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have b2 (m l : ℤ) : cexp (((-(m*s) + l*t) * (q/2) : ℝ) * I) = cexp ((-(m*s) * (q/2) : ℝ) * I) * cexp ((l*t * (q/2) : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have b3 (m l : ℤ) : cexp ((m * φ + l * ψ : ℝ) * I) = cexp ((m * φ : ℝ) * I) * cexp ((l * ψ : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [turned_exp, mul_zero, Real.cos_zero, ofReal_one, one_mul, b1, b2, b3]
  set G := cexp (-(ε:ℂ) * p)
  set H := cexp (-(ε:ℂ) * q)
  set U := ∑ m ∈ harm, oddCoef m * cexp ((m * (φ + s * (p/2) - s * (q/2)) : ℝ) * I) with hU
  set V := ∑ l ∈ harm, evenCoef l * cexp ((l * (ψ + t * (p/2) + t * (q/2)) : ℝ) * I) with hV
  have t1 : ∑ m ∈ harm, -oddCoef m * cexp ((m * φ : ℝ) * I) * (Y * (G * cexp ((m*s * (p/2) : ℝ) * I)) * (H * cexp ((-(m*s) * (q/2) : ℝ) * I))) = -(Y * G * H) * U := by
    rw [hU, mul_sum]; exact sum_congr rfl fun m _ => by rw [o]; ring
  have t2 : ∑ l ∈ harm, evenCoef l * cexp ((l * ψ : ℝ) * I) * (Y * (G * cexp ((l*t * (p/2) : ℝ) * I)) * (Z * (H * cexp ((l*t * (q/2) : ℝ) * I)))) = Y * Z * G * H * V := by
    rw [hV, mul_sum]; exact sum_congr rfl fun m _ => by rw [e]; ring
  have t3 : ∑ m ∈ harm, ∑ l ∈ harm, -oddCoef m * evenCoef l * (cexp ((m * φ : ℝ) * I) * cexp ((l * ψ : ℝ) * I)) *
      (G * (cexp ((m*s * (p/2) : ℝ) * I) * cexp ((l*t * (p/2) : ℝ) * I)) * (Z * (H * (cexp ((-(m*s) * (q/2) : ℝ) * I) * cexp ((l*t * (q/2) : ℝ) * I))))) = -(Z * G * H) * (U * V) := by
    rw [hU, hV, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by rw [o, e]; ring
  rw [t1, t2, t3]
  push_cast
  rw [odd_sum, even_sum, ← hU, ← hV]
  linear_combination (-(G * H * Z * U * V)) * SC

theorem angle {a : ℝ} (a0 : 0 < a) (a1 : a < 1) : 0 < Real.arccos (1 - 2*a) ∧ Real.arccos (1 - 2*a) < Real.pi ∧ Real.cos (Real.arccos (1 - 2*a)) = 1 - 2*a :=
  ⟨Real.arccos_pos.mpr (by linarith), lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by
    have := Real.arccos_eq_pi.mp h; linarith, Real.cos_arccos (by linarith) (by linarith)⟩

theorem corner_first {a b : ℝ} (a0 : 0 < a) (a1 : a < 1) : IsCorner a b Real.pi 0 (Real.arccos (1 - 2*a)) 1 (-1) := by
  obtain ⟨p, l, e⟩ := angle a0 a1
  refine ⟨p, l, Or.inl rfl, Or.inr rfl, fun x y => ?_⟩
  rw [symbol, Real.cos_add_pi, add_zero, e]; ring
theorem corner_second {a b : ℝ} (b0 : 0 < b) (b1 : b < 1) : IsCorner a b 0 Real.pi (Real.arccos (1 - 2*b)) (-1) 1 := by
  obtain ⟨p, l, e⟩ := angle b0 b1
  refine ⟨p, l, Or.inr rfl, Or.inl rfl, fun x y => ?_⟩
  rw [symbol, Real.cos_add_pi, add_zero, e]; ring
theorem corner_both {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a + b < 1) : IsCorner a b Real.pi Real.pi (Real.arccos (1 - 2*(a+b))) 1 1 := by
  obtain ⟨p, l, e⟩ := angle (add_pos a0 b0) ab
  refine ⟨p, l, Or.inl rfl, Or.inl rfl, fun x y => ?_⟩
  rw [symbol, Real.cos_add_pi, Real.cos_add_pi, e]; ring

/-- A bounded factor does not change a limit statement: late sums are within `1` of what the corner says. -/
theorem late_bound {u v c : ℕ → ℂ} {r : ℂ} {K : ℝ} (h : Tendsto (fun k => u k - v k) atTop (𝓝 0)) (hc : ∀ k, ‖c k‖ ≤ 1) (hv : ∀ k, ‖c k * v k + r‖ ≤ K) :
    ∀ᶠ k in atTop, ‖c k * u k + r‖ ≤ K + 1 := by
  have n := h.norm
  rw [norm_zero] at n
  filter_upwards [n.eventually (gt_mem_nhds one_pos)] with k hk
  rw [show c k * u k + r = c k * (u k - v k) + (c k * v k + r) by ring, add_comm K]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hv k))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc k)).trans hk.le

theorem coef_small {c : ℂ} (h : ‖c‖ ≤ 9/16) (u : ℝ) : ‖c * cexp (u * I)‖ ≤ 1 := by
  rw [norm_mul, norm_exp_ofReal_mul_I]; linarith

/-- **A negative value at every late step.** Two active directions with `a i + a j < 1` are enough. Nothing is asked of the other weights. -/
theorem negative_every_late (a : ι → ℝ) {i j : ι} (hij : i ≠ j) (ai : 0 < a i) (aj : 0 < a j) (s : a i + a j < 1) :
    ∃ K, ∀ k, K ≤ k → ∃ x, gridPush a k x < 0 := by
  have HA := corner_first (b := a j) ai (by linarith)
  have HB := corner_second (a := a i) aj (by linarith)
  have HC := corner_both ai aj s
  set A := Real.arccos (1 - 2 * a i)
  set B := Real.arccos (1 - 2 * a j)
  set C := Real.arccos (1 - 2 * (a i + a j))
  have sA := Real.sin_pos_of_pos_of_lt_pi HA.pos HA.lt
  have sB := Real.sin_pos_of_pos_of_lt_pi HB.pos HB.lt
  have sC := Real.sin_pos_of_pos_of_lt_pi HC.pos HC.lt
  -- the size of everything that does not grow like `1/ε`
  set K0 := 1 + 4 * (1 / Real.sin A + 1) + 4 * (1 / Real.sin C + 1) + 16 with hK0
  set K1 := 16 * (1 / √(2 * Real.sin C)) with hK1
  have k0 : 0 < K0 := by positivity
  have k1 : 0 < K1 := by positivity
  set y := 16 * (K0 + K1 + 1) with hy
  have y1 : 1 ≤ y := by linarith
  have y0 : 0 < y := by linarith
  set ε := 1/y^2 with hε
  have ε0 : 0 < ε := by positivity
  have rε : √ε = 1/y := by rw [hε, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq y0.le]
  have choice : K0 + K1 / √ε < 1/(16*ε) := by
    have e1 : K1 / √ε = K1 * y := by rw [rε]; field_simp
    have e2 : 1/(16*ε) = (K0 + K1 + 1) * y := by rw [hε]; field_simp; exact hy
    rw [e1, e2]; nlinarith
  have re (t : ℝ) : 0 < (turned ε t).re := by rw [turned_re]; exact ε0
  -- the four corners at late times
  have E0 : ∀ᶠ k : ℕ in atTop, ‖gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) ε ε 0 0 - ((1/(2*ε) : ℝ) : ℂ)‖ ≤ 1 := by
    have n := (tendsto_sub_nhds_zero_iff.mpr (slow_sum a hij ai aj s ε0)).norm
    rw [norm_zero] at n
    exact (n.eventually (gt_mem_nhds one_pos)).mono fun k h => h.le
  have EA : ∀ᶠ k : ℕ in atTop, ∀ m ∈ harm, ‖-oddCoef m * cexp ((m * (((k:ℝ)+1) * A) : ℝ) * I) *
      gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (m * Real.sin A)) (turned ε (-(m * Real.sin A))) Real.pi 0 + taken m / (2*ε)‖ ≤ 1 / Real.sin A + 1 := by
    refine (eventually_all_finset harm).mpr fun m hm => ?_
    exact late_bound (corner_sum a hij ai aj s.le (re _) (re _) (Or.inr rfl) (Or.inl rfl) HA) (fun k => coef_small (by rw [norm_neg]; exact oddCoef_norm m) _)
      fun k => at_first sA ε0 k m hm
  have EC : ∀ᶠ k : ℕ in atTop, ∀ l ∈ harm, ‖evenCoef l * cexp ((l * (((k:ℝ)+1) * C) : ℝ) * I) *
      gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (l * Real.sin C)) (turned ε (l * Real.sin C)) Real.pi Real.pi + taken l / (2*ε)‖ ≤ 1 / Real.sin C + 1 := by
    refine (eventually_all_finset harm).mpr fun l hl => ?_
    exact late_bound (corner_sum a hij ai aj s.le (re _) (re _) (Or.inr rfl) (Or.inr rfl) HC) (fun k => coef_small (evenCoef_norm l) _)
      fun k => at_both sC ε0 k l hl
  have EB : ∀ᶠ k : ℕ in atTop, ∀ m ∈ harm, ∀ l ∈ harm, ‖-oddCoef m * evenCoef l * cexp ((m * (((k:ℝ)+1) * A) + l * (((k:ℝ)+1) * C) : ℝ) * I) *
      gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (m * Real.sin A + l * Real.sin C)) (turned ε (-(m * Real.sin A) + l * Real.sin C)) 0 Real.pi + 0‖ ≤
        1 / (√(2 * Real.sin C) * √ε) + 1 := by
    refine (eventually_all_finset harm).mpr fun m hm => (eventually_all_finset harm).mpr fun l hl => ?_
    have c (k : ℕ) : ‖-oddCoef m * evenCoef l * cexp ((m * (((k:ℝ)+1) * A) + l * (((k:ℝ)+1) * C) : ℝ) * I)‖ ≤ 1 := by
      refine coef_small ?_ _
      rw [norm_mul, norm_neg]
      nlinarith [oddCoef_norm m, evenCoef_norm l, norm_nonneg (oddCoef m), norm_nonneg (evenCoef l)]
    refine late_bound (corner_sum a hij ai aj s.le (re _) (re _) (Or.inl rfl) (Or.inr rfl) HB) c fun k => ?_
    rw [add_zero, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (c k)).trans (at_second sB ε0 sC k m l hl)
  obtain ⟨K, hK⟩ := eventually_atTop.mp (E0.and (EA.and (EC.and EB)))
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨e0, eA, eC, eB⟩ := hK k hk
  by_contra hn
  push Not at hn
  set p : (ι → ℤ) → ℝ := fun x => (x i / √(a i * (k+1)))^2
  set q : (ι → ℤ) → ℝ := fun x => (x j / √(a j * (k+1)))^2
  set W := ∑ x ∈ box k, gridPush a k x * lens ε (Real.sin A) (Real.sin C) (((k:ℝ)+1) * A) (((k:ℝ)+1) * C) (p x) (q x) (x i) (x j) with hW
  have W0 : 0 ≤ W := sum_nonneg fun x _ => mul_nonneg (hn x) (lens_nonneg _ _ _ _ _ _ _ _ _)
  have split : (W:ℂ) = gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) ε ε 0 0 +
      ∑ m ∈ harm, -oddCoef m * cexp ((m * (((k:ℝ)+1) * A) : ℝ) * I) *
        gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (m * Real.sin A)) (turned ε (-(m * Real.sin A))) Real.pi 0 +
      ∑ l ∈ harm, evenCoef l * cexp ((l * (((k:ℝ)+1) * C) : ℝ) * I) *
        gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (l * Real.sin C)) (turned ε (l * Real.sin C)) Real.pi Real.pi +
      ∑ m ∈ harm, ∑ l ∈ harm, -oddCoef m * evenCoef l * cexp ((m * (((k:ℝ)+1) * A) + l * (((k:ℝ)+1) * C) : ℝ) * I) *
        gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (m * Real.sin A + l * Real.sin C)) (turned ε (-(m * Real.sin A) + l * Real.sin C)) 0 Real.pi := by
    have pc (x : ι → ℤ) : ((p x : ℝ) : ℂ) = ((x i / √(a i * (k+1)) : ℝ) : ℂ)^2 := ofReal_pow _ _
    have qc (x : ι → ℤ) : ((q x : ℝ) : ℂ) = ((x j / √(a j * (k+1)) : ℝ) : ℂ)^2 := ofReal_pow _ _
    rw [hW, ofReal_sum]
    simp only [ofReal_mul, lens_eq, pc, qc, gsum, mul_add, sum_add_distrib, mul_sum]
    congr 1
    · congr 1
      · congr 1
        rw [sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun x _ => by ring
      · rw [sum_comm]
        exact sum_congr rfl fun m _ => sum_congr rfl fun x _ => by ring
    · rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun l _ => sum_congr rfl fun x _ => by ring
  have ec : (ε:ℂ) ≠ 0 := ofReal_ne_zero.mpr ε0.ne'
  have ts : ∑ m ∈ harm, taken m / (2*(ε:ℂ)) = (9/16) / (2*ε) := by
    rw [harm_sum]; simp only [taken]; norm_num; ring
  have total : ‖(W:ℂ) + ((1/(16*ε) : ℝ) : ℂ)‖ ≤ K0 + K1 / √ε := by
    have e : (W:ℂ) + ((1/(16*ε) : ℝ) : ℂ) = (gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) ε ε 0 0 - ((1/(2*ε) : ℝ) : ℂ)) +
      ∑ m ∈ harm, (-oddCoef m * cexp ((m * (((k:ℝ)+1) * A) : ℝ) * I) *
        gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (m * Real.sin A)) (turned ε (-(m * Real.sin A))) Real.pi 0 + taken m / (2*ε)) +
      ∑ l ∈ harm, (evenCoef l * cexp ((l * (((k:ℝ)+1) * C) : ℝ) * I) *
        gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (l * Real.sin C)) (turned ε (l * Real.sin C)) Real.pi Real.pi + taken l / (2*ε)) +
      ∑ m ∈ harm, ∑ l ∈ harm, (-oddCoef m * evenCoef l * cexp ((m * (((k:ℝ)+1) * A) + l * (((k:ℝ)+1) * C) : ℝ) * I) *
        gsum a i j k (√(a i * (k+1))) (√(a j * (k+1))) (turned ε (m * Real.sin A + l * Real.sin C)) (turned ε (-(m * Real.sin A) + l * Real.sin C)) 0 Real.pi + 0) := by
      rw [sum_add_distrib, sum_add_distrib, ts, split]
      simp only [add_zero]
      have : ((1/(16*ε) : ℝ) : ℂ) = (9/16) / (2*ε) + (9/16) / (2*ε) - ((1/(2*ε) : ℝ) : ℂ) := by push_cast; field_simp; norm_num
      rw [this]; ring
    have hcard : (harm.card : ℝ) = 4 := by norm_num [harm]
    have sA4 := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ eA)
    have sC4 := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ eC)
    have sB4 := (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun m hm => (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ (eB m hm)))
    rw [nsmul_eq_mul, hcard] at sA4 sC4
    rw [nsmul_eq_mul, nsmul_eq_mul, hcard] at sB4
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e0 sA4)) sC4)) sB4).trans (le_of_eq ?_))
    rw [hK0, hK1]; field_simp; ring
  have low : W + 1/(16*ε) ≤ ‖(W:ℂ) + ((1/(16*ε) : ℝ) : ℂ)‖ := by
    rw [← ofReal_add, norm_real]; exact le_abs_self _
  linarith

/-- A case that is not good has two active directions whose weights add up to less than one. -/
theorem two_active (a : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i ≤ 1) (h : ¬ Good a) : ∃ i j, i ≠ j ∧ 0 < a i ∧ 0 < a j ∧ a i + a j < 1 := by
  classical
  unfold Good at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h1
  have ai : 0 < a i := by simpa using hi
  have aj : 0 < a j := by simpa using hj
  refine ⟨i, j, hij, ai, aj, ?_⟩
  by_contra ge
  have pr : ∑ l ∈ {i, j}, a l = a i + a j := sum_pair hij
  have add := sum_sdiff (f := a) (subset_univ ({i, j} : Finset ι))
  have pos := sum_nonneg fun l (_ : l ∈ univ \ ({i, j} : Finset ι)) => a0 l
  have z := (sum_eq_zero_iff_of_nonneg fun l _ => a0 l).mp (show ∑ l ∈ univ \ {i, j}, a l = 0 by linarith)
  have e : ({l | 0 < a l} : Finset ι) = {i, j} := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hl
      by_contra hn
      exact hl.ne' (z l (by simpa using hn))
    · rintro (rfl | rfl) <;> assumption
  exact h2 (by rw [e, card_pair hij]) (by linarith)

/-- In every case that is not good there is a negative value at every late step. -/
theorem bad_every_late (a : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i ≤ 1) (h : ¬ Good a) : ∃ K, ∀ k, K ≤ k → ∃ x, gridPush a k x < 0 := by
  obtain ⟨i, j, hij, ai, aj, lt⟩ := two_active a a0 s h
  exact negative_every_late a hij ai aj lt

/-- **The complete answer for late steps.** The response is free of negative values at infinitely many steps exactly when it is free of them at all steps. -/
theorem often_nonneg_iff (a : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i ≤ 1) : (∀ K, ∃ k, K ≤ k ∧ ∀ x, 0 ≤ gridPush a k x) ↔ Good a := by
  refine ⟨fun h => ?_, fun h K => ⟨K, le_rfl, good_nonneg a a0 s h K⟩⟩
  by_contra hb
  obtain ⟨K, hK⟩ := bad_every_late a a0 s hb
  obtain ⟨k, hk, h0⟩ := h K
  obtain ⟨x, hx⟩ := hK k hk
  exact absurd (h0 x) (not_le.mpr hx)

/-- The plane: two positive weights. -/
theorem plane_every_late (a b : ℝ) (a0 : 0 < a) (b0 : 0 < b) (s : a + b < 1) : ∃ K, ∀ k, K ≤ k → ∃ m n, planePush a b k m n < 0 := by
  obtain ⟨K, hK⟩ := negative_every_late ![a, b] (i := 0) (j := 1) (by decide) a0 b0 s
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨x, hx⟩ := hK k hk
  rw [gridPush_plane] at hx
  exact ⟨_, _, hx⟩
end FluxWitnessP10
