import Dimension

/- Experimental branch derivation. Adapted from codebydaksh/FluxWitness, phase9b/Dimension.lean
   (Apache-2.0), gridPush_negative. The change is to hit the prescribed layer
   by adding the entire rounding deficit to a single coordinate. -/
namespace FluxWitnessP9b
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gridPush_negative_prescribed (a : ι → ℝ) (a0 : ∀ i, 0 < a i)
    (s : ∑ i, a i = 1) (d : 3 ≤ Fintype.card ι) (N : ℕ)
    (hN : (1 + (Fintype.card ι : ℝ))^2 * (∑ i, 1 / a i) < (N : ℝ)) :
    ∃ x : ι → ℤ, gridPush a (N + 2) x < 0 := by
  set D : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hD
  set R : ℝ := ∑ i, 1 / a i with hR
  change (1+D)^2 * R < (N : ℝ) at hN
  have hd : (3:ℝ) ≤ D := by rw [hD]; exact_mod_cast d
  have R0 : 0 ≤ R := sum_nonneg fun i _ => by have := a0 i; positivity
  have N0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have a1 (i : ι) : a i ≤ 1 := by rw [← s]; exact single_le_sum (fun j _ => (a0 j).le) (mem_univ i)
  obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let q : ι → ℕ := fun i => ⌈a i * N⌉₊
  have q1 (i : ι) : a i * N ≤ q i := Nat.le_ceil _
  have q2 (i : ι) : (q i : ℝ) < a i * N + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (a0 i).le N0.le)
  have qlo : (N : ℝ) ≤ ∑ i, (q i : ℝ) := by
    calc (N : ℝ) = ∑ i, a i * N := by rw [← sum_mul, s, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => q1 i
  have qhi : (∑ i, (q i : ℝ)) ≤ N + (Fintype.card ι : ℝ) := by
    calc _ ≤ ∑ i, (a i * N + 1) := sum_le_sum fun i _ => (q2 i).le
      _ = _ := by rw [sum_add_distrib, ← sum_mul, s, one_mul]; simp
  have lo : N ≤ ∑ i, q i := by exact_mod_cast qlo
  have hi : (∑ i, q i) ≤ N + Fintype.card ι := by exact_mod_cast qhi
  let t := N + Fintype.card ι - ∑ i, q i
  have tD : (t : ℝ) ≤ D := by
    have ht : t ≤ Fintype.card ι := by unfold t; omega
    rw [hD]
    exact_mod_cast ht
  let p : ι → ℕ := fun i => q i + (if i = j then t else 0)
  have total : (∑ i, p i) = N + Fintype.card ι := by
    simp only [p, sum_add_distrib]
    rw [show (∑ i : ι, if i = j then t else 0) = t by simp]
    unfold t
    omega
  have p1 (i : ι) : a i * N ≤ p i := by
    apply le_trans (q1 i)
    exact_mod_cast (show q i ≤ p i from Nat.le_add_right _ _)
  have p2 (i : ι) : (p i : ℝ) < a i * N + 1 + D := by
    have e : p i ≤ q i + t := by simp only [p]; split_ifs <;> omega
    have e' : (p i : ℝ) ≤ (q i : ℝ) + t := by exact_mod_cast e
    linarith [q2 i]
  have p0 (i : ι) : (0:ℝ) < p i := lt_of_lt_of_le (mul_pos (a0 i) N0) (p1 i)
  set S : ℝ := ∑ i, (p i : ℝ) with hS
  have sumEq : S = N + D := by rw [hS, hD]; exact_mod_cast total
  have S1 : (N : ℝ) ≤ S := by linarith
  have S2 : S ≤ N + D := sumEq.le
  have S0 : 0 < S := lt_of_lt_of_le N0 S1
  let n : ι → ℕ := fun i => p i - 1
  have hn (i : ι) : (n i : ℝ) + 1 = p i := by
    have : 0 < p i := by exact_mod_cast p0 i
    have : n i + 1 = p i := by simp only [n]; omega
    exact_mod_cast this
  have sn : ((∑ i, n i : ℕ) : ℝ) = S - D := by
    push_cast
    rw [hS, hD, eq_sub_iff_add_eq, ← sum_congr rfl fun i _ => hn i, sum_add_distrib]
    simp
  -- the sum in the condition is a little above `1/S`
  have ratio : ratioSum a n < 1/S + 1/S^2 := by
    have split : ratioSum a n = 1/S + ∑ i, (p i - a i * S)^2 / (S^2 * p i) := by
      have e (i : ι) : (p i - a i * S)^2 / (S^2 * p i) = p i / S^2 - 2 / S * a i + a i^2 / (n i + 1) := by
        have := (p0 i).ne'
        rw [hn]
        field_simp
        ring
      rw [sum_congr rfl fun i _ => e i, sum_add_distrib, sum_sub_distrib, ← sum_div, ← mul_sum, s, ← hS, ratioSum]
      field_simp
      ring
    rw [split]
    have each (i : ι) : (p i - a i * S)^2 / (S^2 * p i) ≤ (1+D)^2 / (S^2 * N) * (1 / a i) := by
      have h1 : a i * N ≤ a i * S := mul_le_mul_of_nonneg_left S1 (a0 i).le
      have h2 : a i * S ≤ a i * N + D := by nlinarith [a0 i, a1 i, mul_le_mul_of_nonneg_left S2 (a0 i).le]
      have h3 : (p i - a i * S)^2 ≤ (1+D)^2 := by
        apply sq_le_sq'
        · linarith [p1 i]
        · linarith [p2 i]
      calc _ ≤ (1+D)^2 / (S^2 * (a i * N)) := by
            have := a0 i
            gcongr
            exact p1 i
        _ = _ := by have := (a0 i).ne'; field_simp
    have small : (1+D)^2 / (S^2 * N) * R < 1/S^2 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hN (show 0 < S^2 by positivity)]
    have := sum_le_sum fun i (_ : i ∈ univ) => each i
    rw [← mul_sum, ← hR] at this
    linarith
  have atN : (∑ i, n i) = N := by
    have eq : ((∑ i, n i : ℕ) : ℝ) = N := by linarith
    exact_mod_cast eq
  refine ⟨fun i => (n i : ℤ), ?_⟩
  rw [← atN]
  rw [(gridPush_layers a _ _ n (fun i => by simp)).2.2.2 rfl, s]
  have w : 0 < spread a n := mul_pos (by positivity) (prod_pos fun i _ => by have := a0 i; positivity)
  have q : (0:ℝ) ≤ (∑ i, n i : ℕ) := by positivity
  have r0 : 0 ≤ ratioSum a n := sum_nonneg fun i _ => by positivity
  refine mul_neg_of_pos_of_neg w (mul_neg_of_pos_of_neg (by push_cast at q ⊢; linarith) ?_)
  have k1 : ((∑ i, n i + 2 : ℕ) : ℝ) ≤ S - 1 := by push_cast at sn ⊢; linarith
  have : ((∑ i, n i + 2 : ℕ) : ℝ) * ratioSum a n < 1 := by
    calc _ ≤ (S - 1) * ratioSum a n := mul_le_mul_of_nonneg_right k1 r0
      _ ≤ (S - 1) * (1/S + 1/S^2) := mul_le_mul_of_nonneg_left ratio.le (by push_cast at k1 q; linarith)
      _ = 1 - 1/S^2 := by field_simp; ring
      _ < 1 := by have : 0 < 1/S^2 := by positivity
                  linarith
  simp only [sub_self]
  linarith

theorem gridPush_negative_every_late (a : ι → ℝ) (a0 : ∀ i, 0 < a i)
    (s : ∑ i, a i = 1) (d : 3 ≤ Fintype.card ι) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ x : ι → ℤ, gridPush a k x < 0 := by
  obtain ⟨M,hM⟩ := exists_nat_gt ((1 + (Fintype.card ι : ℝ))^2 * (∑ i, 1 / a i))
  refine ⟨M + 2, ?_⟩
  intro k hk
  have h : M ≤ k - 2 := by omega
  have hr : (M : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast h
  have res := gridPush_negative_prescribed a a0 s d (k - 2) (lt_of_lt_of_le hM hr)
  rwa [Nat.sub_add_cancel (show 2 ≤ k by omega)] at res

#print axioms gridPush_negative_every_late
end FluxWitnessP9b
