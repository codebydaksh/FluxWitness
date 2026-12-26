import PlaneKernel

/-! The same question in any number of dimensions.

The three outermost layers of the response have a closed form in every dimension. It shows that dimension two is the borderline: from three
dimensions on, the scheme has negative values at its largest timestep, for every ratio of the directions. -/
namespace FluxWitnessP9b
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One push at the origin of a grid with directions `ι`, followed by the leapfrog scheme with weights `a i = (c dt / h i)²`. -/
def gridPush (a : ι → ℝ) : ℕ → (ι → ℤ) → ℝ
  | 0 => fun x => if x = 0 then 1 else 0
  | 1 => fun x => 2 * (1 - ∑ i, a i) * gridPush a 0 x +
      ∑ i, a i * (gridPush a 0 (x + Pi.single i 1) + gridPush a 0 (x - Pi.single i 1))
  | k+2 => fun x => 2 * (1 - ∑ i, a i) * gridPush a (k+1) x +
      ∑ i, a i * (gridPush a (k+1) (x + Pi.single i 1) + gridPush a (k+1) (x - Pi.single i 1)) - gridPush a k x

/-- `n` holds the distances of `x` from the origin in each direction. -/
def Dist (x : ι → ℤ) (n : ι → ℕ) : Prop := ∀ i, (x i).natAbs = n i

/-- One step away from the origin, and one step towards it. -/
def away (n : ι → ℕ) (i : ι) : ι → ℕ := Function.update n i (n i + 1)
def towards (n : ι → ℕ) (i : ι) : ι → ℕ := Function.update n i (n i - 1)

theorem sum_away (n : ι → ℕ) (i : ι) : ∑ j, away n i j = ∑ j, n j + 1 := by
  rw [away, sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, ← add_sum_erase univ n (mem_univ i)]
  ring

omit [Fintype ι] in
theorem away_towards (n : ι → ℕ) (i : ι) (h : n i ≠ 0) : away (towards n i) i = n := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [away, towards]; omega
  · simp [away, towards, hj]

theorem sum_towards (n : ι → ℕ) (i : ι) (h : n i ≠ 0) : ∑ j, towards n i j + 1 = ∑ j, n j := by
  rw [← sum_away, away_towards n i h]

omit [Fintype ι] in
/-- The two neighbours of a point in one direction. -/
theorem two_neighbours (f : (ι → ℤ) → ℝ) (x : ι → ℤ) (n : ι → ℕ) (hx : Dist x n) (i : ι) (u v : ℝ)
    (hu : ∀ y, Dist y (away n i) → f y = u) (hv : n i ≠ 0 → ∀ y, Dist y (towards n i) → f y = v) :
    f (x + Pi.single i 1) + f (x - Pi.single i 1) = u + if n i = 0 then u else v := by
  have hi := hx i
  have plus (m : ℕ) (hm : (x i + 1).natAbs = m) : Dist (x + Pi.single i 1) (Function.update n i m) := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hm
    · simpa [hj] using hx j
  have minus (m : ℕ) (hm : (x i - 1).natAbs = m) : Dist (x - Pi.single i 1) (Function.update n i m) := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa using hm
    · simpa [hj] using hx j
  by_cases h0 : n i = 0
  · rw [ite_eq_left h0, hu _ (plus _ (by omega)), hu _ (minus _ (by omega))]
  · rw [ite_eq_right h0]
    rcases lt_or_ge (x i) 0 with h | h
    · rw [hv h0 _ (plus _ (by omega)), hu _ (minus _ (by omega)), add_comm]
    · rw [hu _ (plus _ (by omega)), hv h0 _ (minus _ (by omega))]

/-- The value on the front. -/
noncomputable def spread (a : ι → ℝ) (n : ι → ℕ) : ℝ := (∑ i, n i).factorial * ∏ i, (a i ^ n i / (n i).factorial)

theorem spread_away (a : ι → ℝ) (n : ι → ℕ) (i : ι) :
    a i * spread a (away n i) = spread a n * ((∑ j, n j : ℕ) + 1) * (a i^2 / (n i + 1)) := by
  have h : ∏ j, (a j ^ (away n i j) / ((away n i j).factorial : ℝ)) =
      a i / (n i + 1) * ∏ j, (a j ^ n j / ((n j).factorial : ℝ)) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => a j ^ n j / ((n j).factorial : ℝ)) (mem_univ i)]
    rw [prod_congr rfl (g := fun j => a j ^ n j / ((n j).factorial : ℝ)) (fun j hj => by
      simp [away, (mem_erase.mp hj).1])]
    have h1 : ((n i).factorial : ℝ) ≠ 0 := by positivity
    have h3 : (n i:ℝ) + 1 ≠ 0 := by positivity
    simp only [away, Function.update_self, Nat.factorial_succ]
    push_cast
    field_simp
    try ring
  rw [spread, spread, h, sum_away, Nat.factorial_succ]
  push_cast
  ring

theorem spread_towards (a : ι → ℝ) (n : ι → ℕ) (i : ι) (h : n i ≠ 0) :
    a i * spread a (towards n i) * (∑ j, n j : ℕ) = spread a n * n i := by
  have key := spread_away a (towards n i) i
  have hs : ((∑ j, towards n i j : ℕ) : ℝ) + 1 = (∑ j, n j : ℕ) := by exact_mod_cast sum_towards n i h
  have hn : ((towards n i i : ℕ) : ℝ) + 1 = n i := by
    have : towards n i i + 1 = n i := by simp [towards]; omega
    exact_mod_cast this
  have n0 : (n i : ℝ) ≠ 0 := by exact_mod_cast h
  rw [away_towards n i h, hs, hn] at key
  by_cases ha : a i = 0
  · have : spread a n = 0 := by
      rw [spread, prod_eq_zero (mem_univ i), mul_zero]
      simp [ha, h]
    rw [ha, this]; ring
  · field_simp at key
    linarith

/-- The left side of the condition for a negative value. -/
noncomputable def ratioSum (a : ι → ℝ) (n : ι → ℕ) : ℝ := ∑ i, a i^2 / (n i + 1)

theorem ratioSum_towards (a : ι → ℝ) (n : ι → ℕ) (i : ι) (h : n i ≠ 0) :
    n i * ratioSum a (towards n i) = n i * ratioSum a n + a i^2 / (n i + 1) := by
  have n0 : (n i : ℝ) ≠ 0 := by exact_mod_cast h
  have hn : ((towards n i i : ℕ) : ℝ) + 1 = n i := by
    have : towards n i i + 1 = n i := by simp [towards]; omega
    exact_mod_cast this
  rw [ratioSum, ratioSum, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase univ (fun j => a j^2 / ((n j:ℝ) + 1)) (mem_univ i), hn,
    sum_congr rfl (g := fun j => a j^2 / ((n j:ℝ) + 1)) (fun j hj => by simp [towards, (mem_erase.mp hj).1])]
  have n1 : (n i : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- What is known about the values `j` steps after the push. -/
def Layers (a : ι → ℝ) (j : ℕ) (G : (ι → ℤ) → ℝ) : Prop := ∀ (x : ι → ℤ) (n : ι → ℕ), Dist x n →
  (j < ∑ i, n i → G x = 0) ∧
  (∑ i, n i = j → G x = spread a n) ∧
  (∑ i, n i + 1 = j → G x = 2 * (1 - ∑ i, a i) * j * spread a n) ∧
  (∑ i, n i + 2 = j → G x = spread a n * ((j-1) * (j * (ratioSum a n + 2 * (1 - ∑ i, a i)^2) - 1)))

theorem layers_step (a : ι → ℝ) (j : ℕ) (G : (ι → ℤ) → ℝ) (H : Layers a j G) (x : ι → ℤ) (n : ι → ℕ) (hx : Dist x n) :
    let S := 2 * (1 - ∑ i, a i) * G x + ∑ i, a i * (G (x + Pi.single i 1) + G (x - Pi.single i 1))
    (j + 1 < ∑ i, n i → S = 0) ∧
    (∑ i, n i = j + 1 → S = spread a n) ∧
    (∑ i, n i = j → S = 2 * (1 - ∑ i, a i) * (j+1) * spread a n) ∧
    (∑ i, n i + 1 = j → S = spread a n * (j * ((j+1) * (ratioSum a n + 2 * (1 - ∑ i, a i)^2) - 1)) + spread a n) := by
  have sa := sum_away n
  have st := sum_towards n
  set c := 1 - ∑ i, a i with hc
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [(H x n hx).1 (by omega), mul_zero, zero_add]
    refine sum_eq_zero fun i _ => ?_
    rw [two_neighbours G x n hx i 0 0 (fun y hy => (H y _ hy).1 (by rw [sa]; omega))
      (fun h0 y hy => (H y _ hy).1 (by have := st i h0; omega))]
    simp
  · rw [(H x n hx).1 (by omega), mul_zero, zero_add]
    have j1 : (j:ℝ) + 1 ≠ 0 := by positivity
    have hs : ((∑ j, n j : ℕ) : ℝ) = j + 1 := by exact_mod_cast h
    have T (i : ι) : a i * (G (x + Pi.single i 1) + G (x - Pi.single i 1)) = spread a n / (j+1) * n i := by
      rw [two_neighbours G x n hx i 0 (spread a (towards n i)) (fun y hy => (H y _ hy).1 (by rw [sa]; omega))
        (fun h0 y hy => (H y _ hy).2.1 (by have := st i h0; omega))]
      split_ifs with h0
      · simp [h0]
      · have := spread_towards a n i h0
        rw [hs] at this
        field_simp
        linarith
    rw [sum_congr rfl fun i _ => T i, ← mul_sum, ← Nat.cast_sum, hs, div_mul_cancel₀ _ j1]
  · rw [(H x n hx).2.1 h]
    have hs : ((∑ j, n j : ℕ) : ℝ) = j := by exact_mod_cast h
    have T (i : ι) : a i * (G (x + Pi.single i 1) + G (x - Pi.single i 1)) = 2 * c * spread a n * n i := by
      rw [two_neighbours G x n hx i 0 (2 * c * j * spread a (towards n i)) (fun y hy => (H y _ hy).1 (by rw [sa]; omega))
        (fun h0 y hy => (H y _ hy).2.2.1 (by have := st i h0; omega))]
      split_ifs with h0
      · simp [h0]
      · have := spread_towards a n i h0
        rw [hs] at this
        linear_combination 2 * c * this
    rw [sum_congr rfl fun i _ => T i, ← mul_sum, ← Nat.cast_sum, hs]
    ring
  · rw [(H x n hx).2.2.1 h]
    have hs : ((∑ j, n j : ℕ) : ℝ) = j - 1 := by rw [← h]; push_cast; ring
    have T (i : ι) : a i * (G (x + Pi.single i 1) + G (x - Pi.single i 1)) =
        spread a n * (2 * j) * (a i^2 / (n i + 1)) + spread a n * (j * (ratioSum a n + 2 * c^2) - 1) * n i := by
      rw [two_neighbours G x n hx i (spread a (away n i))
        (spread a (towards n i) * ((j-1) * (j * (ratioSum a (towards n i) + 2 * c^2) - 1)))
        (fun y hy => (H y _ hy).2.1 (by rw [sa]; omega)) (fun h0 y hy => (H y _ hy).2.2.2 (by have := st i h0; omega))]
      have e1 := spread_away a n i
      rw [hs] at e1
      split_ifs with h0
      · have : (n i : ℝ) = 0 := by exact_mod_cast h0
        rw [this] at e1 ⊢
        linear_combination 2 * e1
      · have e2 := spread_towards a n i h0
        have e3 := ratioSum_towards a n i h0
        rw [hs] at e2
        linear_combination e1 + (j * (ratioSum a (towards n i) + 2 * c^2) - 1) * e2 + spread a n * j * e3
    rw [sum_congr rfl fun i _ => T i, sum_add_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum, hs, ← ratioSum]
    ring

/-- The three outermost layers in any dimension, `k` steps after the push. -/
theorem gridPush_layers (a : ι → ℝ) : ∀ k : ℕ, Layers a k (gridPush a k)
  | 0 => by
    intro x n hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => by omega, fun h => by omega⟩
    · have : x ≠ 0 := by
        rintro rfl
        have : ∀ i, n i = 0 := fun i => by simpa using (hx i).symm
        simp [this] at h
      simp [gridPush, this]
    · have h0 : ∀ i, n i = 0 := fun i => (sum_eq_zero_iff.mp h) i (mem_univ i)
      have : x = 0 := funext fun i => by simpa [h0 i] using hx i
      simp [gridPush, this, spread, h0]
  | 1 => by
    intro x n hx
    obtain ⟨s0, s1, s2, -⟩ := layers_step a 0 _ (gridPush_layers a 0) x n hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => by omega⟩
    · rw [gridPush]; exact s0 h
    · rw [gridPush]; exact s1 h
    · rw [gridPush]; simpa using s2 (by omega)
  | k+2 => by
    intro x n hx
    obtain ⟨p0, p1, -, -⟩ := gridPush_layers a k x n hx
    obtain ⟨s0, s1, s2, s3⟩ := layers_step a (k+1) _ (gridPush_layers a (k+1)) x n hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [gridPush]; simp only []; rw [s0 (by omega), p0 (by omega), sub_zero]
    · rw [gridPush]; simp only []; rw [s1 (by omega), p0 (by omega), sub_zero]
    · rw [gridPush]; simp only []; rw [s2 (by omega), p0 (by omega), sub_zero]; push_cast; ring
    · rw [gridPush]; simp only []; rw [s3 (by omega), p1 (by omega)]; push_cast; ring

/-- **From three dimensions on, positivity fails at the largest timestep**, for every ratio of the directions. -/
theorem gridPush_negative (a : ι → ℝ) (a0 : ∀ i, 0 < a i) (s : ∑ i, a i = 1) (d : 3 ≤ Fintype.card ι) :
    ∃ (k : ℕ) (x : ι → ℤ), gridPush a k x < 0 := by
  -- `N` is large, and the point is as close as possible to `N` times the ratio of the directions
  set D : ℝ := ((Fintype.card ι : ℕ) : ℝ) with hD
  set R : ℝ := ∑ i, 1 / a i with hR
  obtain ⟨N, hN⟩ := exists_nat_gt ((1+D)^2 * R)
  have hd : (3:ℝ) ≤ D := by rw [hD]; exact_mod_cast d
  have R0 : 0 ≤ R := sum_nonneg fun i _ => by have := a0 i; positivity
  have N0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have a1 (i : ι) : a i ≤ 1 := by rw [← s]; exact single_le_sum (fun j _ => (a0 j).le) (mem_univ i)
  let p : ι → ℕ := fun i => ⌈a i * N⌉₊
  have p1 (i : ι) : a i * N ≤ p i := Nat.le_ceil _
  have p2 (i : ι) : (p i : ℝ) < a i * N + 1 := Nat.ceil_lt_add_one (mul_nonneg (a0 i).le N0.le)
  have p0 (i : ι) : (0:ℝ) < p i := lt_of_lt_of_le (mul_pos (a0 i) N0) (p1 i)
  set S : ℝ := ∑ i, (p i : ℝ) with hS
  have S1 : (N:ℝ) ≤ S := by
    calc (N:ℝ) = ∑ i, a i * N := by rw [← sum_mul, s, one_mul]
      _ ≤ S := sum_le_sum fun i _ => p1 i
  have S2 : S ≤ N + D := by
    calc S ≤ ∑ i, (a i * N + 1) := sum_le_sum fun i _ => (p2 i).le
      _ = N + D := by rw [sum_add_distrib, ← sum_mul, s, one_mul]; simp [hD]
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
  refine ⟨∑ i, n i + 2, fun i => n i, ?_⟩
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
omit [Fintype ι] [DecidableEq ι] in
/-- For two directions this is the scheme of `PlaneKernel.lean`. -/
theorem gridPush_plane (a b : ℝ) : ∀ (k : ℕ) (x : Fin 2 → ℤ), gridPush ![a, b] k x = planePush a b k (x 0) (x 1)
  | 0, x => by
    have : x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by rw [funext_iff, Fin.forall_fin_two]; rfl
    simp only [gridPush, planePush, this]
  | 1, x => by
    have h (y : Fin 2 → ℤ) : y = 0 ↔ y 0 = 0 ∧ y 1 = 0 := by rw [funext_iff, Fin.forall_fin_two]; rfl
    simp only [gridPush, planePush, h, Fin.sum_univ_two]
    simp
    ring_nf
  | k+2, x => by
    simp only [gridPush, planePush, Fin.sum_univ_two, gridPush_plane a b (k+1), gridPush_plane a b k]
    simp
    ring

/-- **Two dimensions are the borderline.** At the largest timestep the property holds for two directions, and by `gridPush_negative` it fails
for three or more. -/
theorem gridPush_two (a : Fin 2 → ℝ) (a0 : ∀ i, 0 ≤ a i) (s : ∑ i, a i = 1) (k : ℕ) (x : Fin 2 → ℤ) : 0 ≤ gridPush a k x := by
  rw [Fin.sum_univ_two] at s
  have : a = ![a 0, a 1] := by funext i; fin_cases i <;> rfl
  rw [this, gridPush_plane]
  exact planePush_nonneg _ _ (a0 0) (a0 1) s k _ _

end FluxWitnessP9b
