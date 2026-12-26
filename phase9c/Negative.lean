import Weights

/-! Two directions whose weights add up to less than one always give negative values, at infinitely many times, in any number of dimensions. -/
namespace FluxWitnessP9c
open FluxWitnessP9b Finset Real

/-- The four frequencies never resonate: two of them never add up to the others, up to full turns. -/
theorem no_resonance {a b A B C : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a + b < 1) (hA : cos A = 1 - 2*a) (hB : cos B = 1 - 2*b)
    (hC : cos C = 1 - 2*a - 2*b) (sA : 0 < sin A) (sB : 0 < sin B) : cos (A+B) ≠ cos C ∧ cos (A-B) ≠ cos C := by
  have p : 0 < sin A * sin B := mul_pos sA sB
  have q : (sin A * sin B)^2 = 16 * (a*b) * ((1-a)*(1-b)) := by rw [mul_pow, Real.sin_sq, Real.sin_sq, hA, hB]; ring
  have m : 0 < a*b := mul_pos a0 b0
  constructor
  · rw [Real.cos_add, hA, hB, hC]
    intro h
    have e : sin A * sin B = 4*(a*b) := by linear_combination -h
    rw [e] at q
    nlinarith [mul_pos m (show 0 < 1 - a - b by linarith)]
  · rw [Real.cos_sub, hA, hB, hC]
    intro h
    nlinarith

/-- Every other combination of the frequencies stays away from the special values. -/
theorem gaps {A B C : ℝ} (h1 : cos (A+B) ≠ cos C) (h2 : cos (A-B) ≠ cos C) : ∃ m, 0 < m ∧ m ≤ 1 ∧
    m ≤ |cos (A-B+C) - 1| ∧ m ≤ |cos (A-B-C) - 1| ∧ m ≤ |cos (A+B+C) - 1| ∧ m ≤ |cos (A+B-C) - 1| ∧
    m ≤ |cos (B+C) - cos A| ∧ m ≤ |cos (B-C) - cos A| ∧ m ≤ |cos (A+C) - cos B| ∧ m ≤ |cos (A-C) - cos B| ∧
    m ≤ |cos (A-B) - cos C| ∧ m ≤ |cos (A+B) - cos C| := by
  have full {t : ℝ} (h : cos t = 1) : ∃ n : ℤ, t = 2 * n * π := by
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff t).mp h
    exact ⟨n, by linarith⟩
  have same {s t : ℝ} (n : ℤ) (h : t = 2*n*π + s ∨ t = 2*n*π - s) : cos s = cos t := Real.cos_eq_cos_iff.mpr ⟨n, h⟩
  have g1 : cos (A-B+C) - 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := full (sub_eq_zero.mp h); exact h2 (same n (Or.inr (by linarith))).symm
  have g2 : cos (A-B-C) - 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := full (sub_eq_zero.mp h); exact h2 (same n (Or.inl (by linarith))).symm
  have g3 : cos (A+B+C) - 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := full (sub_eq_zero.mp h); exact h1 (same n (Or.inr (by linarith))).symm
  have g4 : cos (A+B-C) - 1 ≠ 0 := fun h => by
    obtain ⟨n, hn⟩ := full (sub_eq_zero.mp h); exact h1 (same n (Or.inl (by linarith))).symm
  have g5 : cos (B+C) - cos A ≠ 0 := fun h => by
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.mp (sub_eq_zero.mp h)
    · exact h2 (same n (Or.inl (by linarith))).symm
    · exact h1 (same n (Or.inr (by linarith))).symm
  have g6 : cos (B-C) - cos A ≠ 0 := fun h => by
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.mp (sub_eq_zero.mp h)
    · exact h2 (same n (Or.inr (by linarith))).symm
    · exact h1 (same n (Or.inl (by linarith))).symm
  have g7 : cos (A+C) - cos B ≠ 0 := fun h => by
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.mp (sub_eq_zero.mp h)
    · exact h2 (same (-n) (Or.inr (by push_cast; linarith))).symm
    · exact h1 (same n (Or.inr (by linarith))).symm
  have g8 : cos (A-C) - cos B ≠ 0 := fun h => by
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.mp (sub_eq_zero.mp h)
    · exact h2 (same (-n) (Or.inl (by push_cast; linarith))).symm
    · exact h1 (same n (Or.inl (by linarith))).symm
  have g9 : cos (A-B) - cos C ≠ 0 := sub_ne_zero.mpr h2
  have g10 : cos (A+B) - cos C ≠ 0 := sub_ne_zero.mpr h1
  obtain ⟨m, m0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ [1, |cos (A-B+C) - 1|, |cos (A-B-C) - 1|, |cos (A+B+C) - 1|, |cos (A+B-C) - 1|,
      |cos (B+C) - cos A|, |cos (B-C) - cos A|, |cos (A+C) - cos B|, |cos (A-C) - cos B|, |cos (A-B) - cos C|, |cos (A+B) - cos C|], m ≤ t := by
    have (l : List ℝ) (h : ∀ t ∈ l, 0 < t) : ∃ m : ℝ, 0 < m ∧ ∀ t ∈ l, m ≤ t := by
      induction l with
      | nil => exact ⟨1, one_pos, by simp⟩
      | cons x l ih =>
        obtain ⟨m, m0, hm⟩ := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
        refine ⟨min x m, lt_min (h x List.mem_cons_self) m0, fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hm t ht)
    refine this _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, abs_pos]
    exact ⟨one_pos, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  exact ⟨m, m0, hm⟩

/-- One step in time of the weighted sum, written with single frequencies. -/
theorem split_product (n A B C w0 w1 w2 w3 : ℝ) :
    (1 + sin (n*A) * sin (n*B) * cos (n*C)) * w0 - (sin (n*A) + sin (n*B) * cos (n*C)) * w1 -
      (sin (n*B) + sin (n*A) * cos (n*C)) * w2 + (cos (n*C) + sin (n*A) * sin (n*B)) * w3 =
    cos (n*0) * w0 + 1/4 * (cos (n*(A-B+C)) * w0 + cos (n*(A-B-C)) * w0 - cos (n*(A+B+C)) * w0 - cos (n*(A+B-C)) * w0) -
      sin (n*A) * w1 - 1/2 * (sin (n*(B+C)) * w1 + sin (n*(B-C)) * w1) -
      sin (n*B) * w2 - 1/2 * (sin (n*(A+C)) * w2 + sin (n*(A-C)) * w2) +
      cos (n*C) * w3 + 1/2 * (cos (n*(A-B)) * w3 - cos (n*(A+B)) * w3) := by
  simp only [mul_add n, mul_sub n, mul_zero, Real.cos_zero, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

theorem split_sum (N : ℕ) (r A B C w0 w1 w2 w3 : ℝ) :
    ∑ k ∈ range N, r^(k+1) * ((1 + sin ((k+1)*A) * sin ((k+1)*B) * cos ((k+1)*C)) * wave w0 k -
      (sin ((k+1)*A) + sin ((k+1)*B) * cos ((k+1)*C)) * wave w1 k - (sin ((k+1)*B) + sin ((k+1)*A) * cos ((k+1)*C)) * wave w2 k +
      (cos ((k+1)*C) + sin ((k+1)*A) * sin ((k+1)*B)) * wave w3 k) =
    cosSum N r 0 w0 + 1/4 * (cosSum N r (A-B+C) w0 + cosSum N r (A-B-C) w0 - cosSum N r (A+B+C) w0 - cosSum N r (A+B-C) w0) -
      sinSum N r A w1 - 1/2 * (sinSum N r (B+C) w1 + sinSum N r (B-C) w1) -
      sinSum N r B w2 - 1/2 * (sinSum N r (A+C) w2 + sinSum N r (A-C) w2) +
      cosSum N r C w3 + 1/2 * (cosSum N r (A-B) w3 - cosSum N r (A+B) w3) := by
  simp only [cosSum, sinSum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [split_product]
  ring

/-- A term without resonance is bounded. -/
theorem off {r m ω h c : ℝ} (m0 : 0 < m) (r0 : 0 < r) (hω : m ≤ |cos ω - c|) (hh : |h - c| ≤ m/4) (hr : |r + 1/r - 2| ≤ m/2) :
    |poleRe (place r ω h) (width r ω)| ≤ 1/m ∧ |poleIm (place r ω h) (width r ω)| ≤ 1/m := by
  refine pole_bound m0 ?_
  have e : place r ω h = 2 * (cos ω - c) - (2 * (h - c) - (r + 1/r - 2) * cos ω) := by unfold place; ring
  have t : |2 * (h - c) - (r + 1/r - 2) * cos ω| ≤ m := by
    calc _ ≤ |2 * (h-c)| + |(r + 1/r - 2) * cos ω| := abs_sub _ _
      _ = 2 * |h-c| + |r + 1/r - 2| * |cos ω| := by rw [abs_mul, abs_mul, abs_two]
      _ ≤ 2 * (m/4) + m/2 * 1 := by gcongr; exact Real.abs_cos_le_one ω
      _ = m := by ring
  rw [e]
  have := abs_sub_abs_le_abs_sub (2 * (cos ω - c)) (2 * (h - c) - (r + 1/r - 2) * cos ω)
  rw [abs_mul, abs_two] at this
  linarith

/-- What remains after all bounded terms are taken out: the lowest frequency, the highest, and the two in between. -/
noncomputable def core (a b r A B C x y : ℝ) : ℝ :=
  (1/((r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y)))) -
      poleRe ((2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) (width r C)) -
    poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (width r A) -
    poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (width r B)

theorem half_cos (t : ℝ) : 1 - cos t ≤ t^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

theorem pointwise {a b r m ε A B C x y : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ab : a + b < 1) (hA : cos A = 1 - 2*a) (hB : cos B = 1 - 2*b)
    (hC : cos C = 1 - 2*a - 2*b) (m0 : 0 < m) (g : m ≤ |cos (A-B+C) - 1| ∧ m ≤ |cos (A-B-C) - 1| ∧ m ≤ |cos (A+B+C) - 1| ∧
      m ≤ |cos (A+B-C) - 1| ∧ m ≤ |cos (B+C) - cos A| ∧ m ≤ |cos (B-C) - cos A| ∧ m ≤ |cos (A+C) - cos B| ∧ m ≤ |cos (A-C) - cos B| ∧
      m ≤ |cos (A-B) - cos C| ∧ m ≤ |cos (A+B) - cos C|) (r0 : 0 < r) (hr : |r + 1/r - 2| ≤ m/2) (hε : ε^2 ≤ m/2)
    (hx : x ∈ Set.Icc 0 ε) (hy : y ∈ Set.Icc 0 ε) (N : ℕ) (close : ∀ h, |h| ≤ 1 → ∀ ω,
      |cosSum N r ω h - poleRe (place r ω h) (width r ω)| ≤ 1 ∧ |sinSum N r ω h - poleIm (place r ω h) (width r ω)| ≤ 1) :
    ∑ k ∈ range N, r^(k+1) * ((1 + sin ((k+1)*A) * sin ((k+1)*B) * cos ((k+1)*C)) * wave (symbol a b (x+0) (y+0)) k -
      (sin ((k+1)*A) + sin ((k+1)*B) * cos ((k+1)*C)) * wave (symbol a b (x+π) (y+0)) k -
      (sin ((k+1)*B) + sin ((k+1)*A) * cos ((k+1)*C)) * wave (symbol a b (x+0) (y+π)) k +
      (cos ((k+1)*C) + sin ((k+1)*A) * sin ((k+1)*B)) * wave (symbol a b (x+π) (y+π)) k) ≤
    core a b r A B C x y + (4 + 4 * (1 + 1/m)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := g
  rw [split_sum]
  have x1 := half_cos x
  have y1 := half_cos y
  have x2 : 0 ≤ 1 - cos x := by linarith [Real.cos_le_one x]
  have y2 : 0 ≤ 1 - cos y := by linarith [Real.cos_le_one y]
  have xε : x^2 ≤ ε^2 := pow_le_pow_left₀ hx.1 hx.2 2
  have yε : y^2 ≤ ε^2 := pow_le_pow_left₀ hy.1 hy.2 2
  have X1 : a * (1 - cos x) ≤ a * (m/4) := by gcongr; linarith
  have Y1 : b * (1 - cos y) ≤ b * (m/4) := by gcongr; linarith
  have X0 : 0 ≤ a * (1 - cos x) := mul_nonneg a0.le x2
  have Y0 : 0 ≤ b * (1 - cos y) := mul_nonneg b0.le y2
  have XY : a * (m/4) + b * (m/4) ≤ m/4 := by nlinarith
  have h0 : symbol a b (x+0) (y+0) = 1 - (a * (1 - cos x) + b * (1 - cos y)) := by simp only [symbol, add_zero]; ring
  have h1 : symbol a b (x+π) (y+0) = cos A + (a * (1 - cos x) - b * (1 - cos y)) := by
    simp only [symbol, add_zero, Real.cos_add_pi, hA]; ring
  have h2 : symbol a b (x+0) (y+π) = cos B + (b * (1 - cos y) - a * (1 - cos x)) := by
    simp only [symbol, add_zero, Real.cos_add_pi, hB]; ring
  have h3 : symbol a b (x+π) (y+π) = cos C + (a * (1 - cos x) + b * (1 - cos y)) := by
    simp only [symbol, Real.cos_add_pi, hC]; ring
  have small (u v : ℝ) : |symbol a b u v| ≤ 1 := by
    have cu := abs_le.mp (Real.abs_cos_le_one u)
    have cv := abs_le.mp (Real.abs_cos_le_one v)
    rw [abs_le, symbol]
    constructor <;> nlinarith [mul_nonneg a0.le (show 0 ≤ 1 + cos u by linarith), mul_nonneg b0.le (show 0 ≤ 1 + cos v by linarith),
      mul_nonneg a0.le (show 0 ≤ 1 - cos u by linarith), mul_nonneg b0.le (show 0 ≤ 1 - cos v by linarith)]
  have d0 : |symbol a b (x+0) (y+0) - 1| ≤ m/4 := by rw [h0, abs_le]; constructor <;> linarith
  have d1 : |symbol a b (x+π) (y+0) - cos A| ≤ m/4 := by rw [h1, abs_le]; constructor <;> linarith
  have d2 : |symbol a b (x+0) (y+π) - cos B| ≤ m/4 := by rw [h2, abs_le]; constructor <;> linarith
  have d3 : |symbol a b (x+π) (y+π) - cos C| ≤ m/4 := by rw [h3, abs_le]; constructor <;> linarith
  -- the bounded terms
  have cB {ω h c : ℝ} (hω : m ≤ |cos ω - c|) (hh : |h - c| ≤ m/4) (h1 : |h| ≤ 1) : |cosSum N r ω h| ≤ 1 + 1/m := by
    have := abs_add_le (cosSum N r ω h - poleRe (place r ω h) (width r ω)) (poleRe (place r ω h) (width r ω))
    rw [sub_add_cancel] at this
    linarith [(close h h1 ω).1, (off m0 r0 hω hh hr).1]
  have sB {ω h c : ℝ} (hω : m ≤ |cos ω - c|) (hh : |h - c| ≤ m/4) (h1 : |h| ≤ 1) : |sinSum N r ω h| ≤ 1 + 1/m := by
    have := abs_add_le (sinSum N r ω h - poleIm (place r ω h) (width r ω)) (poleIm (place r ω h) (width r ω))
    rw [sub_add_cancel] at this
    linarith [(close h h1 ω).2, (off m0 r0 hω hh hr).2]
  have t1 := abs_le.mp (cB g1 d0 (small _ _))
  have t2 := abs_le.mp (cB g2 d0 (small _ _))
  have t3 := abs_le.mp (cB g3 d0 (small _ _))
  have t4 := abs_le.mp (cB g4 d0 (small _ _))
  have t5 := abs_le.mp (sB g5 d1 (small _ _))
  have t6 := abs_le.mp (sB g6 d1 (small _ _))
  have t7 := abs_le.mp (sB g7 d2 (small _ _))
  have t8 := abs_le.mp (sB g8 d2 (small _ _))
  have t9 := abs_le.mp (cB g9 d3 (small _ _))
  have t10 := abs_le.mp (cB g10 d3 (small _ _))
  -- the four main terms
  have u0 := abs_le.mp (close _ (small (x+0) (y+0)) 0).1
  have u1 := abs_le.mp (close _ (small (x+π) (y+0)) A).2
  have u2 := abs_le.mp (close _ (small (x+0) (y+π)) B).2
  have u3 := abs_le.mp (close _ (small (x+π) (y+π)) C).1
  have v0 : poleRe (place r 0 (symbol a b (x+0) (y+0))) (width r 0) =
      1/((r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y)))) := by
    have e : place r 0 (symbol a b (x+0) (y+0)) = (r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) := by
      rw [h0, place, Real.cos_zero]; ring
    rw [e, width, Real.sin_zero, mul_zero, poleRe]
    generalize (r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) = q
    by_cases hq : q = 0
    · simp [hq]
    · field_simp; simp
  have v1 : poleIm (place r A (symbol a b (x+π) (y+0))) (width r A) =
      poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (width r A) := by
    have e : place r A (symbol a b (x+π) (y+0)) = -(2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) := by
      rw [h1, place]; ring
    rw [e, poleIm, poleIm, neg_sq]
  have v2 : poleIm (place r B (symbol a b (x+0) (y+π))) (width r B) =
      poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (width r B) := by
    congr 1; rw [h2, place]; ring
  have v3 : poleRe (place r C (symbol a b (x+π) (y+π))) (width r C) =
      - poleRe ((2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) (width r C) := by
    have e : place r C (symbol a b (x+π) (y+π)) = -((2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) := by
      rw [h3, place]; ring
    rw [e, poleRe, poleRe, neg_sq, neg_div]
  rw [v0] at u0; rw [v1] at u1; rw [v2] at u2; rw [v3] at u3
  unfold core
  linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2, t9.1, t9.2, t10.1, t10.2,
    u0.1, u0.2, u1.1, u1.2, u2.1, u2.2, u3.1, u3.2]

theorem cont_core {a b r A B C : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ρ0 : 0 < r + 1/r - 2) (wA : width r A ≠ 0) (wB : width r B ≠ 0)
    (wC : width r C ≠ 0) : Cont (fun x y => 1/((r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y)))) -
      poleRe ((2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) (width r C)) ∧
    Cont (fun x y => poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (width r A)) ∧
    Cont (fun x y => poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (width r B)) := by
  refine ⟨Continuous.sub (Continuous.div continuous_const (by fun_prop) fun p => ?_)
      (cont_pole (f := fun x y => (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) (by unfold Cont; fun_prop) wC).1,
    (cont_pole (f := fun x y => 2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (by unfold Cont; fun_prop) wA).2,
    (cont_pole (f := fun x y => 2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (by unfold Cont; fun_prop) wB).2⟩
  have x2 : 0 ≤ 1 - cos p.1 := by linarith [Real.cos_le_one p.1]
  have y2 : 0 ≤ 1 - cos p.2 := by linarith [Real.cos_le_one p.2]
  positivity

theorem split_core {a b r A B C ε : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ρ0 : 0 < r + 1/r - 2) (wA : width r A ≠ 0) (wB : width r B ≠ 0)
    (wC : width r C ≠ 0) : square ε (fun x y => (ε-x)*(ε-y) * core a b r A B C x y) =
      square ε (fun x y => (ε-x)*(ε-y) * (1/((r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y)))) -
        poleRe ((2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) (width r C))) -
      square ε (fun x y => (ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (width r A)) -
      square ε (fun x y => (ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (width r B)) := by
  obtain ⟨c1, c2, c3⟩ := cont_core (A := A) (B := B) (C := C) a0 b0 ρ0 wA wB wC
  have lam : Continuous fun p : ℝ × ℝ => (ε-p.1)*(ε-p.2) := by fun_prop
  have l1 : Cont (fun x y => (ε-x)*(ε-y) * (1/((r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y)))) -
        poleRe ((2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) (width r C))) := lam.fun_mul c1
  have l2 : Cont (fun x y => (-1) * ((ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (width r A))) :=
    continuous_const.fun_mul (lam.fun_mul c2)
  have l3 : Cont (fun x y => (-1) * ((ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (width r B))) :=
    continuous_const.fun_mul (lam.fun_mul c3)
  have l23 : Cont (fun x y => (-1) * ((ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (width r A)) +
      (-1) * ((ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (width r B))) := l2.fun_add l3
  have e : (fun x y => (ε-x)*(ε-y) * core a b r A B C x y) = fun x y => (ε-x)*(ε-y) * (1/((r + 1/r - 2) + (2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y)))) -
        poleRe ((2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y))) - (r + 1/r - 2) * cos C) (width r C)) +
      ((-1) * ((ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + -((r + 1/r - 2) * cos A)) (width r A)) +
      (-1) * ((ε-x)*(ε-y) * poleIm (2 * (a * (1 - cos x)) - 2 * (b * (1 - cos y)) + (r + 1/r - 2) * cos B) (width r B))) := by
    funext x y; unfold core; ring
  rw [e, square_add l1 l23, square_add l2 l3, square_mul, square_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **The balance is negative.** As `r = 1 - d` goes to 1, the integral of the main terms goes to minus infinity like `log d`. -/
theorem core_integral {a b ε A B C : ℝ} (a0 : 0 < a) (b0 : 0 < b) (ε0 : 0 < ε) (ε1 : ε ≤ 1/2) (sA : 0 < sin A) (sB : 0 < sin B)
    (sC : 0 < sin C) : ∃ κ C0 d0, 0 < κ ∧ 0 < d0 ∧ ∀ d, 0 < d → d ≤ d0 →
      square ε (fun x y => (ε-x)*(ε-y) * core a b (1-d) A B C x y) ≤ C0 - κ * log (1/d) := by
  have sa : 0 < √a := Real.sqrt_pos.mpr a0
  have sb : 0 < √b := Real.sqrt_pos.mpr b0
  have t0 : 0 < √(9/10) := Real.sqrt_pos.mpr (by norm_num)
  have tt : √(9/10) * √(9/10) = 9/10 := Real.mul_self_sqrt (by norm_num)
  have pi0 := Real.pi_pos
  obtain ⟨K1, h1⟩ := cone (ε := ε) (p := √(9/10) * √a) (s := √(9/10) * √b) (c2 := 1/(sin C)^2) ε0 (by positivity) (by positivity) (by positivity)
  obtain ⟨K2, e1, e10, h2⟩ := saddle (ε := ε) a0 b0 ε0 ε1
  set S := √a * √b with hS
  have S0 : 0 < S := mul_pos sa sb
  set c := ε^2 * (π / S) with hc
  have c0 : 0 < c := by positivity
  refine ⟨c * (7/72), c * (5/18) * log 2 + K1 + 2 * (c * (3/16) * log 3) + 2 * K2,
    min (1/2) (min (sin C) (min (sin A / 25) (min (sin B / 25) (e1/3)))), by positivity, by positivity, fun d d0 hd => ?_⟩
  simp only [le_min_iff] at hd
  obtain ⟨d1, d2, d3, d4, d5⟩ := hd
  set r := 1 - d with hr
  have r0 : 0 < r := by linarith
  have r1 : 1/2 ≤ r := by linarith
  have eρ : r + 1/r - 2 = d^2/r := by field_simp; rw [hr]; ring
  have ew (t : ℝ) : width r t = d * (1+r)/r * sin t := by unfold width; field_simp; rw [hr]; ring
  have ρ0 : 0 < r + 1/r - 2 := by rw [eρ]; positivity
  have w0 {t : ℝ} (h : 0 < sin t) : 0 < width r t := by rw [ew]; positivity
  -- the width is at most `3 d` and the pole moves by at most a 25th of it
  have w1 {t : ℝ} (h : 0 < sin t) : width r t ≤ 3 * d := by
    rw [ew]
    have : d * (1+r)/r ≤ 3 * d := by rw [div_le_iff₀ r0]; nlinarith
    calc _ ≤ 3 * d * 1 := mul_le_mul this (Real.sin_le_one t) h.le (by positivity)
      _ = _ := mul_one _
  have w2 {t : ℝ} (h : 0 < sin t) (ht : d ≤ sin t / 25) : r + 1/r - 2 ≤ width r t / 25 := by
    rw [eρ, ew, show d * (1+r)/r * sin t / 25 = d * ((1+r) * (sin t / 25)) / r by ring, sq]
    gcongr
    nlinarith
  have w3 {t : ℝ} (h : 0 < sin t) : log (1/d) - log 3 ≤ log (1/width r t) := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    apply Real.log_le_log (by positivity)
    rw [div_div]
    apply one_div_le_one_div_of_le (w0 h)
    linarith [w1 h]
  have τb (t : ℝ) : |(r + 1/r - 2) * cos t| ≤ r + 1/r - 2 := by
    rw [abs_mul, abs_of_pos ρ0]
    calc _ ≤ (r + 1/r - 2) * 1 := by gcongr; exact Real.abs_cos_le_one t
      _ = _ := mul_one _
  have cv : Cont fun x y => 2 * (a * (1 - cos x)) + 2 * (b * (1 - cos y)) := by unfold Cont; fun_prop
  have q2 (x : ℝ) : 0 ≤ 1 - cos x := by linarith [Real.cos_le_one x]
  have low (x : ℝ) (hx : x ∈ Set.Icc 0 ε) : 9/20 * x^2 ≤ 1 - cos x := by
    have h : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have := (abs_le.mp (Real.cos_bound h)).2
    have x2 : x^2 ≤ 1/4 := by nlinarith [hx.1, hx.2]
    have x4 : |x|^4 = x^2 * x^2 := by rw [show |x|^4 = |x|^2 * |x|^2 by ring, sq_abs]
    rw [x4] at this
    nlinarith [mul_le_mul_of_nonneg_left x2 (sq_nonneg x)]
  have key1 := h1 (r + 1/r - 2) (width r C) ((r + 1/r - 2) * cos C) _ ρ0 (by
      rw [eρ, ew, show d * (1+r)/r * sin C = d * ((1+r) * sin C) / r by ring, sq]; gcongr; nlinarith) (τb C) (by
      rw [eρ, ew, mul_pow, one_div, inv_mul_eq_div, mul_div_assoc, div_self (by positivity), mul_one, div_pow, mul_pow,
        div_le_div_iff₀ r0 (by positivity)]
      nlinarith [mul_pos (pow_pos d0 2) r0, mul_pos (mul_pos (pow_pos d0 2) r0) r0]) cv
    (fun x y => by have := q2 x; have := q2 y; positivity) (fun x hx y hy => by
      rw [mul_pow, mul_pow, sq (√(9/10)), tt, Real.sq_sqrt a0.le, Real.sq_sqrt b0.le]
      nlinarith [mul_le_mul_of_nonneg_left (low x hx) a0.le, mul_le_mul_of_nonneg_left (low y hy) b0.le])
  have key2 := h2 (width r A) (-((r + 1/r - 2) * cos A)) (w0 sA) (by linarith [w1 sA]) (by rw [abs_neg]; exact (τb A).trans (w2 sA d3))
  have key3 := h2 (width r B) ((r + 1/r - 2) * cos B) (w0 sB) (by linarith [w1 sB]) ((τb B).trans (w2 sB d4))
  have split := split_core (A := A) (B := B) (C := C) (ε := ε) a0 b0 ρ0 (w0 sA).ne' (w0 sB).ne' (w0 sC).ne'
  have lC : log (width r C / (r + 1/r - 2)) ≤ log 2 + log (1/d) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (div_pos (w0 sC) ρ0)
    rw [eρ, ew, div_le_iff₀ (by positivity)]
    have : 2 * (1/d) * (d^2/r) = d * 2 / r := by field_simp
    rw [this, show d * (1+r)/r * sin C = d * ((1+r) * sin C) / r by ring]
    gcongr
    nlinarith [Real.sin_le_one C]
  have f1 : ε^2 * (π/(4 * (√(9/10) * √a) * (√(9/10) * √b))) = c * (5/18) := by
    rw [show 4 * (√(9/10) * √a) * (√(9/10) * √b) = 4 * (√(9/10) * √(9/10)) * S by rw [hS]; ring, tt, hc]; field_simp; norm_num
  have f2 : ε^2 * (3 * π/(16 * S)) = c * (3/16) := by rw [hc]; field_simp
  rw [f1] at key1
  rw [f2] at key2 key3
  have k1 := key1.trans (add_le_add_left (mul_le_mul_of_nonneg_left lC (by positivity : 0 ≤ c * (5/18))) K1)
  have k2 := mul_le_mul_of_nonneg_left (w3 sA) (by positivity : 0 ≤ c * (3/16))
  have k3 := mul_le_mul_of_nonneg_left (w3 sB) (by positivity : 0 ≤ c * (3/16))
  rw [split]
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lift_bound {l c M e T : ℝ} (l0 : 0 ≤ l) (l1 : l ≤ e) (M0 : 0 ≤ M) (h : T ≤ c + M) : l * T ≤ l * c + e * M := by
  nlinarith [mul_le_mul_of_nonneg_left h l0, mul_le_mul_of_nonneg_right l1 M0]

theorem tent {ε x y : ℝ} (hx : x ∈ Set.Icc 0 ε) (hy : y ∈ Set.Icc 0 ε) : 0 ≤ (ε-x)*(ε-y) ∧ (ε-x)*(ε-y) ≤ ε^2 := by
  have h1 : 0 ≤ ε - x := by linarith [hx.2]
  have h2 : 0 ≤ ε - y := by linarith [hy.2]
  exact ⟨mul_nonneg h1 h2, by rw [sq]; exact mul_le_mul (by linarith [hx.1]) (by linarith [hy.1]) h2 (hx.1.trans hx.2)⟩

set_option maxHeartbeats 1000000 in
/-- **Negative values at infinitely many times.** Take any two directions of a grid of any dimension. If both weights are positive and they add
up to less than one, then after every time `K` there is a later time at which the response to one push is negative somewhere. -/
theorem negative_infinitely_often (a : ι → ℝ) {i j : ι} (hij : i ≠ j) (ai : 0 < a i) (aj : 0 < a j) (s : a i + a j < 1) (K : ℕ) :
    ∃ k, K ≤ k ∧ ∃ x, gridPush a k x < 0 := by
  by_contra hcon
  push Not at hcon
  -- the frequencies
  have ang (t : ℝ) (t0 : 0 < t) (t1 : t < 1) : cos (arccos (1-2*t)) = 1-2*t ∧ 0 < sin (arccos (1-2*t)) := by
    refine ⟨Real.cos_arccos (by linarith) (by linarith), ?_⟩
    rw [Real.sin_arccos]; exact Real.sqrt_pos.mpr (by nlinarith)
  obtain ⟨hA, sA⟩ := ang (a i) ai (by linarith)
  obtain ⟨hB, sB⟩ := ang (a j) aj (by linarith)
  obtain ⟨hC', sC⟩ := ang (a i + a j) (by linarith) s
  set A := arccos (1 - 2 * a i)
  set B := arccos (1 - 2 * a j)
  set C := arccos (1 - 2 * (a i + a j))
  have hC : cos C = 1 - 2 * a i - 2 * a j := by rw [hC']; ring
  obtain ⟨n1, n2⟩ := no_resonance ai aj s hA hB hC sA sB
  obtain ⟨m, m0, m1, g⟩ := gaps n1 n2
  -- the square
  set ε := min (1/2) m with hε
  have ε0 : 0 < ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1/2 := min_le_left _ _
  have ε2 : ε^2 ≤ m/2 := by nlinarith [min_le_right (1/2) m]
  obtain ⟨κ, C0, d0, κ0, d00, bal⟩ := core_integral (ε := ε) ai aj ε0 ε1 sA sB sC
  let I : ℕ → ℝ := fun k => (1 + sin ((k+1)*A) * sin ((k+1)*B) * cos ((k+1)*C)) * near ε (a i) (a j) 0 0 k -
    (sin ((k+1)*A) + sin ((k+1)*B) * cos ((k+1)*C)) * near ε (a i) (a j) π 0 k -
    (sin ((k+1)*B) + sin ((k+1)*A) * cos ((k+1)*C)) * near ε (a i) (a j) 0 π k +
    (cos ((k+1)*C) + sin ((k+1)*A) * sin ((k+1)*B)) * near ε (a i) (a j) π π k
  have I0 (k : ℕ) (hk : K ≤ k) : 0 ≤ I k :=
    near_nonneg a hij ε k (hcon k hk) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
  set C1 := ∑ k ∈ range K, |I k| with hC1
  set M := 4 + 4 * (1 + 1/m) with hM
  have M0 : 0 < M := by positivity
  -- a time scale at which the balance is below everything else
  obtain ⟨d, d1, d2, d3, d4⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ d0 ∧ d ≤ m/4 ∧ C0 + C1 + M * ε^4 + 1 ≤ κ * log (1/d) := by
    refine ⟨min (min d0 (m/4)) (exp (-((C0 + C1 + M * ε^4 + 1)/κ))), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h : (C0 + C1 + M * ε^4 + 1)/κ ≤ log (1 / min (min d0 (m/4)) (exp (-((C0 + C1 + M * ε^4 + 1)/κ)))) := by
      rw [one_div, Real.log_inv, le_neg]
      calc _ ≤ log (exp (-((C0 + C1 + M * ε^4 + 1)/κ))) := Real.log_le_log (by positivity) (min_le_right _ _)
        _ = _ := Real.log_exp _
    rw [div_le_iff₀ κ0] at h
    linarith
  set r := 1 - d with hr
  have r0 : 0 < r := by linarith
  have r1 : r < 1 := by linarith
  have hρ : |r + 1/r - 2| ≤ m/2 := by
    have e : r + 1/r - 2 = d^2/r := by field_simp; rw [hr]; ring
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ r0]
    nlinarith
  obtain ⟨N0, close⟩ := sums_close r0 r1
  set N := max N0 K with hN
  -- from below
  have below : -C1 ≤ ∑ k ∈ range N, r^(k+1) * I k := by
    have h : ∀ k ∈ range N, (if k < K then -|I k| else 0) ≤ r^(k+1) * I k := by
      intro k _
      have p0 : 0 ≤ r^(k+1) := by positivity
      have p1 : r^(k+1) ≤ 1 := pow_le_one₀ r0.le r1.le
      split_ifs with hk
      · nlinarith [neg_abs_le (I k), abs_nonneg (I k), mul_le_mul_of_nonneg_left (neg_abs_le (I k)) p0,
          mul_le_mul_of_nonneg_right p1 (abs_nonneg (I k))]
      · exact mul_nonneg p0 (I0 k (by omega))
    refine le_trans (le_of_eq ?_) (sum_le_sum h)
    rw [← sum_filter, hC1, ← sum_neg_distrib]
    refine sum_congr ?_ fun _ _ => rfl
    ext k; simp only [mem_filter, mem_range]; omega
  -- from above
  let T : ℕ → ℝ → ℝ → ℝ := fun k x y => (ε-x)*(ε-y) * (r^(k+1) *
    ((1 + sin ((k+1)*A) * sin ((k+1)*B) * cos ((k+1)*C)) * wave (symbol (a i) (a j) (x+0) (y+0)) k -
      (sin ((k+1)*A) + sin ((k+1)*B) * cos ((k+1)*C)) * wave (symbol (a i) (a j) (x+π) (y+0)) k -
      (sin ((k+1)*B) + sin ((k+1)*A) * cos ((k+1)*C)) * wave (symbol (a i) (a j) (x+0) (y+π)) k +
      (cos ((k+1)*C) + sin ((k+1)*A) * sin ((k+1)*B)) * wave (symbol (a i) (a j) (x+π) (y+π)) k))
  have cw (k : ℕ) (α β : ℝ) := cont_wave (a i) (a j) α β ε k
  have eT (k : ℕ) : square ε (T k) = r^(k+1) * I k := by
    have e : T k = fun x y => (r^(k+1) * (1 + sin ((k+1)*A) * sin ((k+1)*B) * cos ((k+1)*C))) *
          ((ε-x)*(ε-y) * wave (symbol (a i) (a j) (x+0) (y+0)) k) +
        ((r^(k+1) * -(sin ((k+1)*A) + sin ((k+1)*B) * cos ((k+1)*C))) * ((ε-x)*(ε-y) * wave (symbol (a i) (a j) (x+π) (y+0)) k) +
        ((r^(k+1) * -(sin ((k+1)*B) + sin ((k+1)*A) * cos ((k+1)*C))) * ((ε-x)*(ε-y) * wave (symbol (a i) (a j) (x+0) (y+π)) k) +
        (r^(k+1) * (cos ((k+1)*C) + sin ((k+1)*A) * sin ((k+1)*B))) * ((ε-x)*(ε-y) * wave (symbol (a i) (a j) (x+π) (y+π)) k))) := by
      funext x y; simp only [T]; ring
    rw [e, square_four _ _ _ _ (cw k 0 0) (cw k π 0) (cw k 0 π) (cw k π π)]
    simp only [I, near]
    ring
  have cT (k : ℕ) : Cont (T k) := by
    refine Continuous.mul (by fun_prop) (continuous_const.mul ?_)
    have w (α β : ℝ) : Continuous fun p : ℝ × ℝ => wave (symbol (a i) (a j) (p.1+α) (p.2+β)) k :=
      (wave_continuous k).comp (by unfold symbol; fun_prop)
    exact (((continuous_const.mul (w 0 0)).sub (continuous_const.mul (w π 0))).sub (continuous_const.mul (w 0 π))).add
      (continuous_const.mul (w π π))
  have w0 {t : ℝ} (h : 0 < sin t) : width r t ≠ 0 := by
    have e : 1/r - r = d * (1+r)/r := by field_simp; rw [hr]; ring
    rw [width, e]; positivity
  have ρ0 : 0 < r + 1/r - 2 := by
    have e : r + 1/r - 2 = d^2/r := by field_simp; rw [hr]; ring
    rw [e]; positivity
  obtain ⟨c1, c2, c3⟩ := cont_core (A := A) (B := B) (C := C) ai aj ρ0 (w0 sA) (w0 sB) (w0 sC)
  have cc : Cont (fun x y => (ε-x)*(ε-y) * core (a i) (a j) r A B C x y) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ => (ε-p.1)*(ε-p.2)).fun_mul ((c1.sub c2).sub c3)
  have cM : Cont (fun _ _ : ℝ => ε^2 * M) := continuous_const
  have above : ∑ k ∈ range N, r^(k+1) * I k ≤ (C0 - κ * log (1/d)) + ε^2 * M * ε^2 := by
    calc _ = square ε (fun x y => ∑ k ∈ range N, T k x y) := by
          rw [square_sum _ _ fun k _ => cT k]; exact sum_congr rfl fun k _ => (eT k).symm
      _ ≤ square ε (fun x y => (ε-x)*(ε-y) * core (a i) (a j) r A B C x y + ε^2 * M) := by
          refine square_mono ε0.le (by unfold Cont; exact continuous_finsetSum _ fun k _ => cT k) (cc.plus cM) fun x hx y hy => ?_
          have h := pointwise ai aj s hA hB hC m0 g r0 hρ ε2 hx hy N (close N (le_max_left _ _))
          simp only [T]
          rw [← mul_sum]
          exact lift_bound (tent hx hy).1 (tent hx hy).2 M0.le h
      _ = square ε (fun x y => (ε-x)*(ε-y) * core (a i) (a j) r A B C x y) + ε^2 * M * ε^2 := by rw [square_add cc cM, square_const]
      _ ≤ _ := by have := bal d d1 d2; gcongr
  nlinarith
end FluxWitnessP9c
