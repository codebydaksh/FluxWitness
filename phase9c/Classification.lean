import Negative
import WaveKernel

/-! **The complete answer**, for one push on an infinite grid. For fixed weights that are not negative and add up to at most one, the response to one push is never negative exactly when
at most one direction is active, or exactly two are and the timestep is the largest one. In every other case it is negative at infinitely many times. -/
namespace FluxWitnessP9c
open FluxWitnessP9 FluxWitnessP9b Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- No active direction: the push stays where it is and grows. -/
theorem gridPush_none (a : ι → ℝ) (h : ∀ i, a i = 0) : ∀ (k : ℕ) (x : ι → ℤ), gridPush a k x = if x = 0 then (k:ℝ) + 1 else 0
  | 0, x => by simp [gridPush]
  | 1, x => by simp only [gridPush, h]; split_ifs <;> norm_num
  | k+2, x => by
    simp only [gridPush, h, gridPush_none a h (k+1), gridPush_none a h k]
    split_ifs <;> push_cast <;> simp <;> ring

/-- A point moved along direction `i` lies on the axis `i` exactly when the point does. -/
theorem on_axis (i l : ι) (x e : ι → ℤ) (hl : l = i) (he : e = Pi.single l 1 ∨ e = -Pi.single l 1) :
    (∀ m, m ≠ i → (x + e) m = 0) ↔ ∀ m, m ≠ i → x m = 0 := by
  subst hl
  refine forall₂_congr fun m hm => ?_
  rcases he with rfl | rfl <;> simp [hm]

/-- One active direction: the scheme on a line. -/
theorem gridPush_line (a : ι → ℝ) (i : ι) (h : ∀ l, l ≠ i → a l = 0) : ∀ (k : ℕ) (x : ι → ℤ),
    gridPush a k x = if ∀ l, l ≠ i → x l = 0 then fundamental (a i) (k+1) (x i) else 0 := by
  have sum1 (f : ι → ℝ) : ∑ l, a l * f l = a i * f i := by
    refine sum_eq_single i (fun l _ hl => by rw [h l hl, zero_mul]) (fun hi => absurd (mem_univ i) hi)
  have s1 : ∑ l, a l = a i := by simpa using sum1 fun _ => 1
  have p (x : ι → ℤ) : (∀ l, l ≠ i → (x + Pi.single i 1 : ι → ℤ) l = 0) ↔ ∀ l, l ≠ i → x l = 0 := on_axis i i x _ rfl (Or.inl rfl)
  have q (x : ι → ℤ) : (∀ l, l ≠ i → (x - Pi.single i 1 : ι → ℤ) l = 0) ↔ ∀ l, l ≠ i → x l = 0 := by
    rw [sub_eq_add_neg]; exact on_axis i i x _ rfl (Or.inr rfl)
  have base (x : ι → ℤ) : gridPush a 0 x = if ∀ l, l ≠ i → x l = 0 then fundamental (a i) 1 (x i) else 0 := by
    have : x = 0 ↔ (∀ l, l ≠ i → x l = 0) ∧ x i = 0 := by
      refine ⟨by rintro rfl; simp, fun ⟨u, v⟩ => funext fun l => ?_⟩
      by_cases hl : l = i
      · rw [hl]; exact v
      · exact u l hl
    simp only [gridPush, fundamental, this]
    by_cases u : ∀ l, l ≠ i → x l = 0
    · simp only [ite_eq_left u, and_iff_right u]
    · simp only [u, false_and, ite_false]
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact base
  | one =>
    intro x
    simp only [gridPush, sum1, s1]
    have b (y : ι → ℤ) := base y
    simp only [gridPush] at b
    simp only [b, p, q, fundamental, FluxWitnessP9.spread]
    by_cases u : ∀ l, l ≠ i → x l = 0
    · simp only [ite_eq_left u, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, sub_zero]
    · simp only [u, ite_false]; ring
  | more k i0 i1 =>
    intro x
    simp only [gridPush, sum1, s1, i0, i1, p, q]
    by_cases u : ∀ l, l ≠ i → x l = 0
    · simp only [ite_eq_left u, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      rfl
    · simp only [u, ite_false]; ring

/-- Two active directions: the scheme on a plane. -/
theorem gridPush_two_active (a : ι → ℝ) {i j : ι} (hij : i ≠ j) (h : ∀ l, l ≠ i → l ≠ j → a l = 0) : ∀ (k : ℕ) (x : ι → ℤ),
    gridPush a k x = if ∀ l, l ≠ i → l ≠ j → x l = 0 then planePush (a i) (a j) k (x i) (x j) else 0 := by
  have sum2 (f : ι → ℝ) : ∑ l, a l * f l = a i * f i + a j * f j := by
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩), sum_eq_zero, add_zero]
    intro l hl
    rw [h l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1, zero_mul]
  have s2 : ∑ l, a l = a i + a j := by simpa using sum2 fun _ => 1
  have p (x : ι → ℤ) (n : ℤ) (m : ι) (hm : m = i ∨ m = j) :
      (∀ l, l ≠ i → l ≠ j → (x + Pi.single m n : ι → ℤ) l = 0) ↔ ∀ l, l ≠ i → l ≠ j → x l = 0 := by
    refine forall₃_congr fun l h1 h2 => ?_
    have : l ≠ m := by rcases hm with rfl | rfl <;> assumption
    simp [this]
  have q (x : ι → ℤ) (m : ι) (hm : m = i ∨ m = j) :
      (∀ l, l ≠ i → l ≠ j → (x - Pi.single m 1 : ι → ℤ) l = 0) ↔ ∀ l, l ≠ i → l ≠ j → x l = 0 := by
    rw [sub_eq_add_neg, ← Pi.single_neg]; exact p x (-1) m hm
  have base (x : ι → ℤ) : gridPush a 0 x = if ∀ l, l ≠ i → l ≠ j → x l = 0 then planePush (a i) (a j) 0 (x i) (x j) else 0 := by
    have : x = 0 ↔ (∀ l, l ≠ i → l ≠ j → x l = 0) ∧ x i = 0 ∧ x j = 0 := by
      refine ⟨by rintro rfl; simp, fun ⟨u, v, w⟩ => funext fun l => ?_⟩
      by_cases hl : l = i
      · rw [hl]; exact v
      · by_cases hl' : l = j
        · rw [hl']; exact w
        · exact u l hl hl'
    simp only [gridPush, planePush, this]
    by_cases u : ∀ l, l ≠ i → l ≠ j → x l = 0
    · simp only [ite_eq_left u, and_iff_right u]
    · simp only [u, false_and, ite_false]
  intro k
  induction k using Nat.twoStepInduction with
  | zero => exact base
  | one =>
    intro x
    have b (y : ι → ℤ) := base y
    simp only [gridPush] at b
    simp only [gridPush, sum2, s2, b, p _ _ i (Or.inl rfl), p _ _ j (Or.inr rfl), q _ i (Or.inl rfl), q _ j (Or.inr rfl)]
    by_cases u : ∀ l, l ≠ i → l ≠ j → x l = 0
    · simp only [ite_eq_left u, planePush, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
        add_zero, sub_zero]
      ring
    · simp only [u, ite_false]; ring
  | more k i0 i1 =>
    intro x
    simp only [gridPush, sum2, s2, i0, i1, p _ _ i (Or.inl rfl), p _ _ j (Or.inr rfl), q _ i (Or.inl rfl), q _ j (Or.inr rfl)]
    by_cases u : ∀ l, l ≠ i → l ≠ j → x l = 0
    · simp only [ite_eq_left u, planePush, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm,
        add_zero, sub_zero]
      ring
    · simp only [u, ite_false]; ring

open Classical in
/-- At most one active direction, or exactly two at the largest timestep. -/
def Good (a : ι → ℝ) : Prop := #{i | 0 < a i} ≤ 1 ∨ (#{i | 0 < a i} = 2 ∧ ∑ i, a i = 1)

theorem good_nonneg (a : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i ≤ 1) (h : Good a) (k : ℕ) (x : ι → ℤ) : 0 ≤ gridPush a k x := by
  classical
  have off {l : ι} (hl : l ∉ ({i | 0 < a i} : Finset ι)) : a l = 0 :=
    le_antisymm (not_lt.mp fun h => hl (by simpa using h)) (a0 l)
  rcases h with h | ⟨h, e⟩
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h | h
    · rw [gridPush_none a (fun i => off (by simp only [card_eq_zero] at h; convert notMem_empty i)) k x]
      split_ifs <;> positivity
    · obtain ⟨i, hi⟩ := card_eq_one.mp h
      have z : ∀ l, l ≠ i → a l = 0 := fun l hl => off (by convert (by simpa using hl : l ∉ ({i} : Finset ι)))
      rw [gridPush_line a i z k x]
      split_ifs
      · exact fundamental_nonneg _ (a0 i) ((single_le_sum (fun j _ => a0 j) (mem_univ i)).trans s) _ _
      · exact le_rfl
  · obtain ⟨i, j, hij, hs⟩ := card_eq_two.mp h
    have z : ∀ l, l ≠ i → l ≠ j → a l = 0 := fun l h1 h2 => off (by convert (by simp [h1, h2] : l ∉ ({i, j} : Finset ι)))
    have e2 : a i + a j = 1 := by
      rw [← e, ← sum_subset (subset_univ {i, j}) fun l _ hl => z l (by rintro rfl; simp at hl) (by rintro rfl; simp at hl), sum_pair hij]
    rw [gridPush_two_active a hij z k x]
    split_ifs
    · exact planePush_nonneg _ _ (a0 i) (a0 j) e2 _ _ _
    · exact le_rfl

/-- In every other case there are negative values at infinitely many times. -/
theorem bad_negative (a : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i ≤ 1) (h : ¬ Good a) (K : ℕ) : ∃ k, K ≤ k ∧ ∃ x, gridPush a k x < 0 := by
  classical
  unfold Good at h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp h1
  have ai : 0 < a i := by simpa using hi
  have aj : 0 < a j := by simpa using hj
  by_cases lt : a i + a j < 1
  · exact negative_infinitely_often a hij ai aj lt K
  · exfalso
    have pr : ∑ l ∈ {i, j}, a l = a i + a j := sum_pair hij
    have le : ∑ l ∈ ({i, j} : Finset ι), a l ≤ ∑ l, a l := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ => a0 l
    have rest : ∑ l ∈ univ \ {i, j}, a l = 0 := by
      have := sum_sdiff (f := a) (subset_univ ({i, j} : Finset ι))
      have := sum_nonneg fun l (_ : l ∈ univ \ ({i, j} : Finset ι)) => a0 l
      linarith
    have z := (sum_eq_zero_iff_of_nonneg fun l _ => a0 l).mp rest
    have e : ({l | 0 < a l} : Finset ι) = {i, j} := by
      ext l
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hl
        by_contra hn
        exact hl.ne' (z l (by simpa using hn))
      · rintro (rfl | rfl) <;> assumption
    exact h2 (by rw [e, card_pair hij]) (by linarith)

/-- **The classification.** -/
theorem nonneg_iff (a : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i ≤ 1) : (∀ k x, 0 ≤ gridPush a k x) ↔ Good a := by
  refine ⟨fun h => ?_, fun h => good_nonneg a a0 s h⟩
  by_contra hb
  obtain ⟨k, -, x, hx⟩ := bad_negative a a0 s hb 0
  exact absurd (h k x) (not_le.mpr hx)

/-- The same holds if only late times are looked at: one late start is as strict as all times together. -/
theorem eventually_nonneg_iff (a : ι → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i ≤ 1) :
    (∃ K, ∀ k, K ≤ k → ∀ x, 0 ≤ gridPush a k x) ↔ Good a := by
  refine ⟨fun ⟨K, h⟩ => ?_, fun h => ⟨0, fun k _ => good_nonneg a a0 s h k⟩⟩
  by_contra hb
  obtain ⟨k, hk, x, hx⟩ := bad_negative a a0 s hb K
  exact absurd (h k hk x) (not_le.mpr hx)

/-- For the plane with two positive weights: never negative exactly when they add up to one. Weights equal to zero are covered by `nonneg_iff`. -/
theorem plane_iff (a b : ℝ) (a0 : 0 < a) (b0 : 0 < b) (s : a + b ≤ 1) : (∀ k m n, 0 ≤ planePush a b k m n) ↔ a + b = 1 := by
  refine ⟨fun h => ?_, fun h => planePush_nonneg a b a0.le b0.le h⟩
  by_contra hne
  obtain ⟨k, -, x, hx⟩ := negative_infinitely_often ![a, b] (i := 0) (j := 1) (by decide) a0 b0 (lt_of_le_of_ne s hne) 0
  rw [gridPush_plane] at hx
  exact absurd (h k _ _) (not_le.mpr hx)
end FluxWitnessP9c
