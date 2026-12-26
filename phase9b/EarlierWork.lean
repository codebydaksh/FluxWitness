import PlaneKernel

/-! The one-dimensional fact in the notation of earlier papers.

The fact is not new. It is Fact 2 of Ekhad and Zeilberger (1992), it is part of Weinstein's proof of the Bieberbach
conjecture (1991), and Grinshpan (2007) states it for the finite difference wave equation. Boldo, Clément, Filliâtre,
Mayero, Melquiond and Weis (2013, Lemma 2) used it for rounding errors and left it as an axiom in Coq.
Here the statements are matched exactly with `fundamental` of Phase 9. -/

set_option autoImplicit false

namespace FluxWitnessP9b
open FluxWitnessP9 LaurentPolynomial Finset

/-- `λ` of Boldo and others (2013, Section 3.2.2). The index `k = 0` is the push itself. -/
def boldoLambda (a : ℝ) : ℕ → ℤ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | 1 => fun i => if i = -1 ∨ i = 1 then a else if i = 0 then 2 * (1 - a) else 0
  | k+2 => fun i => a * (boldoLambda a (k+1) (i-1) + boldoLambda a (k+1) (i+1)) +
      2 * (1 - a) * boldoLambda a (k+1) i - boldoLambda a k i

/-- Their index is one step behind the one of Phase 9. -/
theorem boldo_shift (a : ℝ) (k : ℕ) (i : ℤ) : boldoLambda a k i = fundamental a (k+1) i := by
  have key : ∀ k, (∀ i, boldoLambda a k i = fundamental a (k+1) i) ∧
      ∀ i, boldoLambda a (k+1) i = fundamental a (k+2) i := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => rfl, fun i => ?_⟩
      show (if i = -1 ∨ i = 1 then a else if i = 0 then 2 * (1 - a) else 0) =
        spread a (fun i => if i = 0 then 1 else 0) i - 0
      unfold spread
      by_cases h0 : i = 0
      · subst h0
        norm_num
      by_cases h1 : i = 1
      · subst h1
        norm_num
      by_cases h2 : i = -1
      · subst h2
        norm_num
      dsimp only
      rw [ite_eq_right (by tauto), ite_eq_right h0, ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    | succ k ih =>
      refine ⟨ih.2, fun i => ?_⟩
      show a * (boldoLambda a (k+1) (i-1) + boldoLambda a (k+1) (i+1)) + 2 * (1 - a) * boldoLambda a (k+1) i -
        boldoLambda a k i = spread a (fundamental a (k+2)) i - fundamental a (k+1) i
      rw [ih.1, ih.2, ih.2, ih.2]
      unfold spread
      ring
  exact (key k).1 i

/-- **Lemma 2 of Boldo and others**, for every `a` from 0 to 1. -/
theorem boldo_lemma_two (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (k : ℕ) (i : ℤ) : 0 ≤ boldoLambda a k i := by
  rw [boldo_shift]
  exact fundamental_nonneg a a0 a1 (k+1) i

/-- One push on the line is one push on a plane grid, added up along the first direction. So the one-dimensional
fact for every `a` is a consequence of the two-dimensional one at the largest timestep. -/
theorem line_from_plane (a : ℝ) (k : ℕ) : ∀ n : ℤ, fundamental a (k+1) n =
    ∑ m ∈ Icc (-(k:ℤ)) k, planePush (1-a) a k m n := by
  have outside : ∀ k : ℕ, (∀ m n : ℤ, (k:ℤ) < |m| → planePush (1-a) a k m n = 0) ∧
      ∀ m n : ℤ, ((k+1 : ℕ):ℤ) < |m| → planePush (1-a) a (k+1) m n = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun m n h => ?_, fun m n h => ?_⟩
      · have : m ≠ 0 := by
          rintro rfl
          simp at h
        simp [planePush, this]
      · have h' : 1 < |m| := by simpa using h
        have h1 : m ≠ 0 := by rintro rfl; simp at h'
        have h2 : m + 1 ≠ 0 := by intro e; have : m = -1 := by omega
                                  subst this; simp at h'
        have h3 : m - 1 ≠ 0 := by intro e; have : m = 1 := by omega
                                  subst this; simp at h'
        simp [planePush, h1, h2, h3]
    | succ k ih =>
      refine ⟨ih.2, fun m n h => ?_⟩
      have h' : (k:ℤ) + 2 < |m| := by push_cast at h; linarith
      have b1 := abs_sub_abs_le_abs_sub m (-1)
      have b2 := abs_sub_abs_le_abs_sub m 1
      rw [sub_neg_eq_add, abs_neg, abs_one] at b1
      rw [abs_one] at b2
      simp only [planePush]
      rw [ih.2 m n (by push_cast; linarith), ih.2 (m+1) n (by push_cast; linarith),
        ih.2 (m-1) n (by push_cast; linarith), ih.2 m (n+1) (by push_cast; linarith),
        ih.2 m (n-1) (by push_cast; linarith), ih.1 m n (by linarith)]
      ring
  -- sums over any larger window agree
  have window (k : ℕ) (M : ℕ) (hM : k ≤ M) (n : ℤ) :
      ∑ m ∈ Icc (-(M:ℤ)) M, planePush (1-a) a k m n = ∑ m ∈ Icc (-(k:ℤ)) k, planePush (1-a) a k m n := by
    symm
    refine sum_subset (Icc_subset_Icc (by omega) (by omega)) fun m _ hm => (outside k).1 m n ?_
    rw [mem_Icc, not_and_or] at hm
    rw [lt_abs]
    omega
  have shifted (k M : ℕ) (hM : k + 1 ≤ M) (n s : ℤ) (hs : s = 1 ∨ s = -1) :
      ∑ m ∈ Icc (-(M:ℤ)) M, planePush (1-a) a k (m+s) n = ∑ m ∈ Icc (-(k:ℤ)) k, planePush (1-a) a k m n := by
    have e : ∑ m ∈ Icc (-(M:ℤ)) M, planePush (1-a) a k (m+s) n =
        ∑ m ∈ Icc (-(M:ℤ) + s) (M + s), planePush (1-a) a k m n := by
      rw [← Finset.map_add_right_Icc, sum_map]
      rfl
    rw [e]
    symm
    refine sum_subset (Icc_subset_Icc (by rcases hs with h | h <;> omega) (by rcases hs with h | h <;> omega))
      fun m _ hm => (outside k).1 m n ?_
    rw [mem_Icc, not_and_or] at hm
    rw [lt_abs]
    omega
  have key : ∀ k : ℕ, (∀ n, fundamental a (k+1) n = ∑ m ∈ Icc (-(k:ℤ)) k, planePush (1-a) a k m n) ∧
      ∀ n, fundamental a (k+2) n = ∑ m ∈ Icc (-((k+1 : ℕ):ℤ)) (k+1 : ℕ), planePush (1-a) a (k+1) m n := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun n => ?_, fun n => ?_⟩
      · rw [show Icc (-((0:ℕ):ℤ)) ((0:ℕ):ℤ) = {0} from rfl, sum_singleton]
        simp [fundamental, planePush]
      · rw [show Icc (-((0+1 : ℕ):ℤ)) ((0+1 : ℕ):ℤ) = {-1, 0, 1} from rfl]
        rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
        show spread a (fun i => if i = 0 then 1 else 0) n - 0 = _
        simp only [planePush, spread]
        norm_num
        split_ifs <;> ring
    | succ k ih =>
      refine ⟨ih.2, fun n => ?_⟩
      show spread a (fundamental a (k+2)) n - fundamental a (k+1) n = _
      have e : ∑ m ∈ Icc (-((k+1+1 : ℕ):ℤ)) (k+1+1 : ℕ), planePush (1-a) a (k+1+1) m n =
          (1-a) * (∑ m ∈ Icc (-((k+1+1 : ℕ):ℤ)) (k+1+1 : ℕ), planePush (1-a) a (k+1) (m+1) n +
            ∑ m ∈ Icc (-((k+1+1 : ℕ):ℤ)) (k+1+1 : ℕ), planePush (1-a) a (k+1) (m+(-1)) n) +
          a * (∑ m ∈ Icc (-((k+1+1 : ℕ):ℤ)) (k+1+1 : ℕ), planePush (1-a) a (k+1) m (n+1) +
            ∑ m ∈ Icc (-((k+1+1 : ℕ):ℤ)) (k+1+1 : ℕ), planePush (1-a) a (k+1) m (n-1)) -
          ∑ m ∈ Icc (-((k+1+1 : ℕ):ℤ)) (k+1+1 : ℕ), planePush (1-a) a k m n := by
        rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun m _ => ?_
        simp only [planePush]
        rw [show m + -1 = m - 1 by ring]
        ring
      rw [e, shifted (k+1) (k+1+1) le_rfl n 1 (Or.inl rfl), shifted (k+1) (k+1+1) le_rfl n (-1) (Or.inr rfl),
        window (k+1) (k+1+1) (by omega), window (k+1) (k+1+1) (by omega), window k (k+1+1) (by omega),
        ← ih.1, ← ih.2, ← ih.2, ← ih.2]
      unfold spread
      ring
  exact (key k).1

end FluxWitnessP9b
