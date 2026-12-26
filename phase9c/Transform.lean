import Dimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! The response to one push, added up against waves.

`total a k f` is the sum of the response after `k` steps, weighted by `f`. Against a product of cosines in two chosen directions it is a
polynomial in the two cosines, in any number of dimensions: all other directions drop out. -/
namespace FluxWitnessP9c
open FluxWitnessP9b Finset

/-- `1, 2h, 4h² - 1, …`: the Chebyshev polynomials of the second kind, by their recurrence. -/
def wave (h : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2 * h
  | k+2 => 2 * h * wave h (k+1) - wave h k

theorem wave_continuous (k : ℕ) : Continuous fun h => wave h k := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [wave]; fun_prop
  | one => simp only [wave]; fun_prop
  | more k h0 h1 => simp only [wave]; fun_prop

theorem wave_bound {h : ℝ} (h1 : |h| ≤ 1) (k : ℕ) : |wave h k| ≤ k + 1 := by
  obtain ⟨l, r⟩ := abs_le.mp h1
  set w := Real.arccos h
  have hw : Real.cos w = h := Real.cos_arccos l r
  have key : ∀ k : ℕ, wave h (k+1) - h * wave h k = Real.cos ((k+1) * w) ∧
      h * wave h (k+1) - wave h k = Real.cos ((k+2) * w) ∧ Real.sin w * wave h k = Real.sin ((k+1) * w) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by simp [wave, hw]; ring, ?_, by simp [wave]⟩
      rw [show ((0:ℕ):ℝ) + 2 = 2 by norm_num, Real.cos_two_mul, hw]; simp only [wave]; ring
    | succ k ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have s2 : Real.sin w ^ 2 = 1 - h^2 := by rw [Real.sin_sq, hw]
      have j3 : Real.sin w * wave h (k+1) = Real.sin ((k+2) * w) := by
        rw [show ((k:ℝ)+2) * w = (k+1) * w + w by ring, Real.sin_add, ← i3, ← i1, hw]; ring
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [show (k:ℝ) + 1 + 1 = k + 2 by ring, ← i2]; simp only [wave]; ring
      · push_cast
        rw [show ((k:ℝ) + 1 + 2) * w = (k+2) * w + w by ring, Real.cos_add, ← i2, ← j3, hw]
        simp only [wave]
        linear_combination (wave h (k+1)) * s2
      · push_cast; rw [show (k:ℝ) + 1 + 1 = k + 2 by ring]; exact j3
  induction k with
  | zero => simp [wave]
  | succ k ih =>
    have e : wave h (k+1) = h * wave h k + Real.cos ((k+1) * w) := by linarith [(key k).1]
    rw [e]; push_cast
    calc _ ≤ |h| * |wave h k| + |Real.cos ((k+1) * w)| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (k + 1) + 1 := add_le_add (mul_le_mul h1 ih (abs_nonneg _) zero_le_one) (Real.abs_cos_le_one _)
      _ = _ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All points at distance at most `k` in each direction. -/
def box (k : ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun _ => Icc (-(k:ℤ)) k

theorem outside_box (a : ι → ℝ) (k : ℕ) (x : ι → ℤ) (h : x ∉ box k) : gridPush a k x = 0 := by
  refine (gridPush_layers a k x (fun i => (x i).natAbs) (fun i => rfl)).1 ?_
  simp only [box, Fintype.mem_piFinset, mem_Icc, not_forall] at h
  obtain ⟨i, hi⟩ := h
  have : k < (x i).natAbs := by omega
  exact lt_of_lt_of_le this (single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i))

noncomputable def total (a : ι → ℝ) (k : ℕ) (f : (ι → ℤ) → ℝ) : ℝ := ∑ᶠ x, gridPush a k x * f x

theorem finite_push (a : ι → ℝ) (k : ℕ) (f : (ι → ℤ) → ℝ) (e : ι → ℤ) :
    (Function.support fun x => gridPush a k (x + e) * f x).Finite := by
  refine ((box k).finite_toSet.preimage (add_left_injective e).injOn).subset fun x hx => ?_
  by_contra h
  exact hx (by simp only []; rw [outside_box a k _ (by simpa using h), zero_mul])

theorem total_eq (a : ι → ℝ) (k : ℕ) (f : (ι → ℤ) → ℝ) : total a k f = ∑ x ∈ box k, gridPush a k x * f x := by
  apply finsum_eq_sum_of_support_subset
  intro x hx
  by_contra h
  exact hx (by simp only []; rw [outside_box a k _ (by simpa using h), zero_mul])

theorem total_shift (a : ι → ℝ) (k : ℕ) (f : (ι → ℤ) → ℝ) (e : ι → ℤ) :
    ∑ᶠ x, gridPush a k (x + e) * f x = total a k fun x => f (x - e) := by
  rw [total, ← finsum_comp_equiv (Equiv.addRight e) (f := fun x => gridPush a k x * f (x - e))]
  simp

/-- One step of the scheme, moved from the response to the weights. -/
theorem total_step (a : ι → ℝ) (k : ℕ) (f : (ι → ℤ) → ℝ) (μ : ι → ℝ)
    (hf : ∀ i x, f (x - Pi.single i 1) + f (x + Pi.single i 1) = 2 * μ i * f x) :
    ∑ᶠ x, (2 * (1 - ∑ i, a i) * gridPush a k x + ∑ i, a i * (gridPush a k (x + Pi.single i 1) + gridPush a k (x - Pi.single i 1))) * f x =
      2 * (1 - ∑ i, a i + ∑ i, a i * μ i) * total a k f := by
  have s0 : (Function.support fun x => gridPush a k x * f x).Finite := by simpa using finite_push a k f 0
  have one (i : ι) : ∑ᶠ x, a i * (gridPush a k (x + Pi.single i 1) * f x + gridPush a k (x + -Pi.single i 1) * f x) =
      2 * (a i * μ i) * total a k f := by
    rw [← mul_finsum,
      finsum_add_distrib (finite_push a k f _) (finite_push a k f _), total_shift, total_shift]
    simp only [sub_neg_eq_add, total]
    have t (e : ι → ℤ) : (Function.support fun x => gridPush a k x * f (x + e)).Finite := by
      simpa using finite_push a k (fun x => f (x + e)) 0
    rw [← finsum_add_distrib (by have := t (-Pi.single i 1); simp only [← sub_eq_add_neg] at this; exact this) (t _)]
    rw [show (fun x => gridPush a k x * f (x - Pi.single i 1) + gridPush a k x * f (x + Pi.single i 1)) =
      fun x => 2 * μ i * (gridPush a k x * f x) from funext fun x => by rw [← mul_add, hf]; ring, ← mul_finsum]
    ring
  have fin (i : ι) : (Function.support fun x => a i * (gridPush a k (x + Pi.single i 1) * f x +
      gridPush a k (x + -Pi.single i 1) * f x)).Finite :=
    (((finite_push a k f _).union (finite_push a k f _)).subset (Function.support_add _ _)).subset
      (Function.support_const_smul_subset (a i) _)
  have e : (fun x => (2 * (1 - ∑ i, a i) * gridPush a k x +
      ∑ i, a i * (gridPush a k (x + Pi.single i 1) + gridPush a k (x - Pi.single i 1))) * f x) =
      fun x => 2 * (1 - ∑ i, a i) * (gridPush a k x * f x) +
        ∑ i, a i * (gridPush a k (x + Pi.single i 1) * f x + gridPush a k (x + -Pi.single i 1) * f x) := by
    funext x
    rw [add_mul, sum_mul]
    congr 1
    · ring
    · exact sum_congr rfl fun i _ => by rw [sub_eq_add_neg]; ring
  have s1 : (Function.support fun x => 2 * (1 - ∑ i, a i) * (gridPush a k x * f x)).Finite :=
    s0.subset fun x hx h => hx (by simp only [] at h ⊢; rw [h, mul_zero])
  rw [e, finsum_add_distrib s1
    ((Set.finite_iUnion fun i => fin i).subset (by
      intro x hx
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hx
      exact Set.mem_iUnion.mpr ⟨i, hi⟩)), ← mul_finsum, finsum_sum_comm _ _ fun i _ => fin i, sum_congr rfl fun i _ => one i,
    ← sum_mul, ← mul_sum, total]
  ring

theorem total_wave (a : ι → ℝ) (f : (ι → ℤ) → ℝ) (μ : ι → ℝ) (f0 : f 0 = 1)
    (hf : ∀ i x, f (x - Pi.single i 1) + f (x + Pi.single i 1) = 2 * μ i * f x) (k : ℕ) :
    total a k f = wave (1 - ∑ i, a i + ∑ i, a i * μ i) k := by
  have h0 : total a 0 f = 1 := by
    rw [total, finsum_eq_single _ 0 (fun x hx => by simp [gridPush, hx])]
    simp [gridPush, f0]
  induction k using Nat.twoStepInduction with
  | zero => rw [h0, wave]
  | one =>
    have := total_step a 0 f μ hf
    rw [h0, mul_one] at this
    rw [wave, ← this, total]
    exact finsum_congr fun x => by simp only [gridPush]
  | more k i0 i1 =>
    have := total_step a (k+1) f μ hf
    rw [i1] at this
    rw [wave, ← this, ← i0, total, total, ← finsum_sub_distrib]
    · exact finsum_congr fun x => by rw [gridPush]; ring
    · have := finite_push a (k+2) f 0
      have h0 := finite_push a k f 0
      refine (this.union h0).subset fun x hx => ?_
      by_contra h
      simp only [Set.mem_union, not_or, Function.notMem_support, add_zero] at h
      apply hx
      have e := h.1
      simp only [gridPush, sub_mul] at e
      simp only []
      linarith [h.2]
    · have := finite_push a k f 0
      simp only [add_zero] at this
      exact this

/-- The average `1 - a - b + a cos x + b cos y`. -/
noncomputable def symbol (a b x y : ℝ) : ℝ := 1 - a - b + a * Real.cos x + b * Real.cos y

/-- **The transform.** Two directions `i ≠ j` are enough, whatever the others are. -/
theorem total_cos (a : ι → ℝ) {i j : ι} (hij : i ≠ j) (k : ℕ) (x y : ℝ) :
    total a k (fun z => Real.cos (z i * x) * Real.cos (z j * y)) = wave (symbol (a i) (a j) x y) k := by
  rw [total_wave a _ (fun l => if l = i then Real.cos x else if l = j then Real.cos y else 1) (by simp)]
  · congr 1
    have h : ∀ l, a l * (if l = i then Real.cos x else if l = j then Real.cos y else 1) =
        a l + (if l = i then a l * (Real.cos x - 1) else 0) + if l = j then a l * (Real.cos y - 1) else 0 := by
      intro l
      by_cases h1 : l = i
      · subst h1; simp [hij]; ring
      · by_cases h2 : l = j
        · simp [h1, h2, hij.symm]; ring
        · simp [h1, h2]
    simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, symbol]
    ring
  · intro l z
    have c (m : ℤ) (t : ℝ) : Real.cos (((m - 1 : ℤ):ℝ) * t) + Real.cos (((m + 1 : ℤ):ℝ) * t) = 2 * Real.cos t * Real.cos (m * t) := by
      push_cast
      rw [sub_mul, add_mul, one_mul, Real.cos_sub, Real.cos_add]; ring
    by_cases h1 : l = i
    · subst h1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero, add_zero, ite_true]
      rw [← add_mul, c]; ring
    · by_cases h2 : l = j
      · subst h2
        simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero, add_zero, ite_true, h1, ite_false]
        rw [← mul_add, c]; ring
      · simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm h1), Pi.single_eq_of_ne (Ne.symm h2), sub_zero, add_zero, h1, h2,
          ite_false]
        ring
end FluxWitnessP9c
