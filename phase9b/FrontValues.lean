import PlaneKernel

/-! What happens below the largest timestep, `a + b < 1`.

After `k` steps the push has reached the points with `|m| + |n| ≤ k`. The values on the three outermost layers have a closed form. The third
one is negative exactly when `a²/p + b²/q + 2 (1-a-b)² < 1/(p+q)`, and for every ratio `a : b` this happens as soon as the timestep is a
little below the largest one. -/
namespace FluxWitnessP9b

/-- Nothing has arrived outside `|m| + |n| ≤ k`. -/
theorem planePush_outside (a b : ℝ) : ∀ (k : ℕ) (m n : ℤ), (k:ℤ) < |m| + |n| → planePush a b k m n = 0
  | 0, m, n, h => by
    have : ¬ (m = 0 ∧ n = 0) := by rintro ⟨rfl, rfl⟩; simp at h
    simp [planePush, this]
  | 1, m, n, h => by
    have h0 : ¬ (m = 0 ∧ n = 0) := by rintro ⟨rfl, rfl⟩; simp at h
    have h1 : ¬ (m + 1 = 0 ∧ n = 0) := by rintro ⟨h', rfl⟩; obtain rfl : m = -1 := by omega
                                          simp at h
    have h2 : ¬ (m - 1 = 0 ∧ n = 0) := by rintro ⟨h', rfl⟩; obtain rfl : m = 1 := by omega
                                          simp at h
    have h3 : ¬ (m = 0 ∧ n + 1 = 0) := by rintro ⟨rfl, h'⟩; obtain rfl : n = -1 := by omega
                                          simp at h
    have h4 : ¬ (m = 0 ∧ n - 1 = 0) := by rintro ⟨rfl, h'⟩; obtain rfl : n = 1 := by omega
                                          simp at h
    simp [planePush, h0, h1, h2, h3, h4]
  | k+2, m, n, h => by
    push_cast at h
    have t1 := abs_sub_abs_le_abs_sub m (m+1)
    have t2 := abs_sub_abs_le_abs_sub m (m-1)
    have t3 := abs_sub_abs_le_abs_sub n (n+1)
    have t4 := abs_sub_abs_le_abs_sub n (n-1)
    have e1 : |m - (m+1)| = 1 := by simp
    have e2 : |m - (m-1)| = 1 := by simp
    have e3 : |n - (n+1)| = 1 := by simp
    have e4 : |n - (n-1)| = 1 := by simp
    simp only [planePush]
    rw [planePush_outside a b (k+1) m n (by push_cast; omega),
      planePush_outside a b (k+1) (m+1) n (by push_cast; omega),
      planePush_outside a b (k+1) (m-1) n (by push_cast; omega),
      planePush_outside a b (k+1) m (n+1) (by push_cast; omega),
      planePush_outside a b (k+1) m (n-1) (by push_cast; omega), planePush_outside a b k m n (by omega)]
    ring

theorem planePush_flip (a b : ℝ) : ∀ (k : ℕ) (m n : ℤ), planePush a b k (-m) n = planePush a b k m n
  | 0, m, n => by simp [planePush]
  | 1, m, n => by
    have h1 : -m + 1 = 0 ↔ m - 1 = 0 := by omega
    have h2 : -m - 1 = 0 ↔ m + 1 = 0 := by omega
    simp only [planePush, h1, h2, neg_eq_zero]
    ring
  | k+2, m, n => by
    simp only [planePush]
    rw [show -m + 1 = -(m - 1) by ring, show -m - 1 = -(m + 1) by ring]
    simp only [planePush_flip a b (k+1), planePush_flip a b k]
    ring

theorem planePush_flip' (a b : ℝ) : ∀ (k : ℕ) (m n : ℤ), planePush a b k m (-n) = planePush a b k m n
  | 0, m, n => by simp [planePush]
  | 1, m, n => by
    have h1 : -n + 1 = 0 ↔ n - 1 = 0 := by omega
    have h2 : -n - 1 = 0 ↔ n + 1 = 0 := by omega
    simp only [planePush, h1, h2, neg_eq_zero]
    ring
  | k+2, m, n => by
    simp only [planePush]
    rw [show -n + 1 = -(n - 1) by ring, show -n - 1 = -(n + 1) by ring]
    simp only [planePush_flip' a b (k+1), planePush_flip' a b k]
    ring

/-- The value on the front: the number of ways to go `m` steps right and `n` steps up, with weights. -/
noncomputable def front (a b : ℝ) (m n : ℕ) : ℝ := (m+n).factorial / (m.factorial * n.factorial) * a^m * b^n

theorem front_right (a b : ℝ) (m n : ℕ) : front a b (m+1) n = front a b m n * (a * (m+n+1) / (m+1)) := by
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (m:ℝ) + 1 ≠ 0 := by positivity
  rw [front, front, show m + 1 + n = (m + n) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem front_up (a b : ℝ) (m n : ℕ) : front a b m (n+1) = front a b m n * (b * (m+n+1) / (n+1)) := by
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (n:ℝ) + 1 ≠ 0 := by positivity
  rw [front, front, ← Nat.add_assoc, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The three outermost layers, `k` steps after the push. -/
theorem planePush_layers (a b : ℝ) : ∀ k : ℕ,
    (∀ m n : ℕ, m + n = k → planePush a b k m n = front a b m n) ∧
    (∀ m n : ℕ, m + n + 1 = k → planePush a b k m n = 2 * (1-a-b) * (m+n+1) * front a b m n) ∧
    (∀ m n : ℕ, m + n + 2 = k → planePush a b k m n = front a b m n * ((m+n+1) *
      ((m+n+2) * (a^2/(m+1) + b^2/(n+1) + 2 * (1-a-b)^2) - 1)))
  | 0 => by
    refine ⟨fun m n h => ?_, fun m n h => by omega, fun m n h => by omega⟩
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp [planePush, front]
  | 1 => by
    refine ⟨fun m n h => ?_, fun m n h => ?_, fun m n h => by omega⟩
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) := by omega
      all_goals norm_num [planePush, front]
    · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
      norm_num [planePush, front]
  | k+2 => by
    obtain ⟨p0, -, -⟩ := planePush_layers a b k
    obtain ⟨q0, q1, q2⟩ := planePush_layers a b (k+1)
    have out (j : ℕ) (m n : ℕ) (h : j < m + n) : planePush a b j (m:ℤ) (n:ℤ) = 0 :=
      planePush_outside a b j m n (by rw [Nat.abs_cast, Nat.abs_cast]; exact_mod_cast h)
    have right (m n : ℕ) : planePush a b (k+1) ((m:ℤ) + 1) n = planePush a b (k+1) ((m+1 : ℕ):ℤ) n := by push_cast; rfl
    have up (m n : ℕ) : planePush a b (k+1) m ((n:ℤ) + 1) = planePush a b (k+1) m ((n+1 : ℕ):ℤ) := by push_cast; rfl
    have left0 (n : ℕ) : planePush a b (k+1) (((0:ℕ):ℤ) - 1) n = planePush a b (k+1) ((1:ℕ):ℤ) n := by
      rw [← planePush_flip]; norm_num
    have down0 (m : ℕ) : planePush a b (k+1) m (((0:ℕ):ℤ) - 1) = planePush a b (k+1) m ((1:ℕ):ℤ) := by
      rw [← planePush_flip']; norm_num
    have left (m n : ℕ) : planePush a b (k+1) (((m+1:ℕ):ℤ) - 1) n = planePush a b (k+1) m n := by push_cast; simp
    have down (m n : ℕ) : planePush a b (k+1) m (((n+1:ℕ):ℤ) - 1) = planePush a b (k+1) m n := by push_cast; simp
    refine ⟨fun m n h => ?_, fun m n h => ?_, fun m n h => ?_⟩
    · simp only [planePush]
      rw [right, up, out _ _ _ (by omega), out _ _ _ (by omega), out _ _ _ (by omega), out k _ _ (by omega)]
      obtain _ | m := m <;> obtain _ | n := n
      · omega
      · rw [left0, down, out _ _ _ (by omega), q0 _ _ (by omega), front_up]
        push_cast; field_simp; ring
      · rw [down0, left, out _ (m+1) _ (by omega), q0 _ _ (by omega), front_right]
        push_cast; field_simp; ring
      · rw [left, down, q0 _ _ (by omega), q0 _ _ (by omega), front_right, front_right, front_up]
        push_cast; field_simp; ring
    · simp only [planePush]
      rw [right, up, out _ (m+1) _ (by omega), out _ _ (n+1) (by omega), out k _ _ (by omega), q0 _ _ (by omega)]
      obtain _ | m := m <;> obtain _ | n := n
      · omega
      · rw [left0, down, out _ _ _ (by omega), q1 _ _ (by omega), front_up]
        push_cast; field_simp; ring
      · rw [down0, left, out _ (m+1) _ (by omega), q1 _ _ (by omega), front_right]
        push_cast; field_simp; ring
      · rw [left, down, q1 _ _ (by omega), q1 _ _ (by omega), front_right, front_right, front_up]
        push_cast; field_simp; ring
    · simp only [planePush]
      rw [right, up, q0 (m+1) _ (by omega), q0 _ (n+1) (by omega), p0 _ _ (by omega), q1 _ _ (by omega)]
      obtain _ | m := m <;> obtain _ | n := n
      · rw [left0, down0, q0 _ _ (by omega), q0 _ _ (by omega)]
        norm_num [front]; ring
      · rw [left0, down, q0 1 (n+1) (by omega), q2 0 n (by omega)]
        simp only [front_right, front_up]
        push_cast; field_simp; ring
      · rw [down0, left, q0 (m+1) 1 (by omega), q2 m 0 (by omega)]
        simp only [front_right, front_up]
        push_cast; field_simp; ring
      · rw [left, down, q2 _ _ (by omega), q2 _ _ (by omega)]
        simp only [front_right, front_up]
        push_cast; field_simp; ring

/-- **A negative value.** With `p = m + 1`, `q = n + 1`: if `a²/p + b²/q + 2 (1-a-b)² < 1/(p+q)`, the value at `(m, n)` is negative
after `p + q` steps. -/
theorem front_negative (a b : ℝ) (a0 : 0 < a) (b0 : 0 < b) (m n : ℕ)
    (h : a^2/(m+1) + b^2/(n+1) + 2 * (1-a-b)^2 < 1/(m+n+2)) : planePush a b (m+n+2) m n < 0 := by
  rw [(planePush_layers a b (m+n+2)).2.2 m n rfl]
  have w : 0 < front a b m n := by unfold front; positivity
  have h2 : (0:ℝ) < m + n + 2 := by positivity
  rw [lt_div_iff₀ h2] at h
  exact mul_neg_of_pos_of_neg w (mul_neg_of_pos_of_neg (by positivity) (by linarith))

/-- **For every ratio `a : b = p : q` in whole numbers**, every timestep that is a little below the largest one gives a negative value. -/
theorem planePush_negative_ratio (m n : ℕ) (c : ℝ) (c0 : 0 < c) (c1 : c < 2/(2*(m+n+2)+1)) (c2 : c < 1) :
    planePush ((1-c) * (m+1)/(m+n+2)) ((1-c) * (n+1)/(m+n+2)) (m+n+2) m n < 0 := by
  have h2 : (0:ℝ) < m + n + 2 := by positivity
  have h1 : 0 < 1 - c := by linarith
  apply front_negative _ _ (by positivity) (by positivity)
  have e : 1 - (1-c) * (m+1)/(m+n+2) - (1-c) * (n+1)/(m+n+2) = c := by field_simp; ring
  have e2 : ((1-c) * (m+1)/(m+n+2))^2/((m:ℝ)+1) + ((1-c) * (n+1)/(m+n+2))^2/((n:ℝ)+1) = (1-c)^2/(m+n+2) := by
    field_simp; ring
  rw [e, e2, lt_div_iff₀ (by positivity)] at *
  rw [add_mul, div_mul_cancel₀ _ h2.ne']
  nlinarith

/-- The condition of `front_negative`, when the cell counts `M`, `N` are as close as possible to the ratio of the two directions. -/
theorem near_ratio (α c M N : ℝ) (M0 : 0 < M) (N0 : 0 < N) (c0 : 0 < c) (c2 : c ≤ 1/128) (k2 : 4 * c * (M + N) < 1 + 4 * c)
    (d : (M - (M+N) * α)^2 ≤ 1) (rem : 1 ≤ c * (M * N)) :
    ((1-c) * α)^2/M + ((1-c) * (1-α))^2/N + 2 * c^2 < 1/(M+N) := by
  have split : α^2/M + (1-α)^2/N = 1/(M+N) + (M - (M+N) * α)^2/(M * N * (M+N)) := by field_simp; ring
  have f : ((1-c) * α)^2/M + ((1-c) * (1-α))^2/N = (1-c)^2 * (α^2/M + (1-α)^2/N) := by ring
  rw [f, split, lt_div_iff₀ (by positivity)]
  have g : (M - (M+N) * α)^2/(M * N * (M+N)) * (M+N) ≤ c := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc _ ≤ c * (M * N) * (M + N) := mul_le_mul_of_nonneg_right (d.trans rem) (by positivity)
      _ = _ := by ring
  have g2 : (1-c)^2 * (1/(M+N) + (M - (M+N) * α)^2/(M * N * (M+N))) * (M+N) ≤ (1-c)^2 * (1 + c) := by
    rw [mul_assoc, add_mul, one_div_mul_cancel (by positivity)]
    gcongr
  nlinarith [mul_pos c0 c0]

/-- **For every ratio of the two directions**, positivity is lost as soon as the timestep is a little below the largest one. With
`c = 1 - a - b`, any `0 < c ≤ α β / 32` gives a negative value, where `a = (1-c) α`, `b = (1-c) β`, `α + β = 1`. -/
theorem planePush_negative_near (α β c : ℝ) (α0 : 0 < α) (β0 : 0 < β) (s : α + β = 1) (c0 : 0 < c) (c1 : c ≤ α * β / 32) :
    ∃ (k : ℕ) (x y : ℤ), planePush ((1-c) * α) ((1-c) * β) k x y < 0 := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1/(4*c) ≤ k ∧ (k:ℝ) < 1/(4*c) + 1 :=
    ⟨⌈1/(4*c)⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hαβ : α * β ≤ 1/4 := by nlinarith [sq_nonneg (α - β)]
  have k1 : 1 ≤ 4 * c * k := by rw [div_le_iff₀ (by positivity)] at hk1; linarith
  have k2 : 4 * c * k < 1 + 4 * c := by
    have := mul_lt_mul_of_pos_left hk2 (show 0 < 4 * c by positivity)
    rwa [mul_add, mul_one_div_cancel (by positivity), mul_one] at this
  have kpos : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk1
  have big : 8 ≤ k * (α * β) := by nlinarith
  have kα : 8 ≤ k * α := by nlinarith [mul_pos kpos α0]
  have kβ : 8 ≤ k * β := by nlinarith [mul_pos kpos β0]
  obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ, k * α ≤ p ∧ (p:ℝ) < k * α + 1 :=
    ⟨⌈k * α⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have kk : k * α + k * β = (k:ℝ) := by rw [← mul_add, s, mul_one]
  have pk : p + 1 < k := by
    have : (p:ℝ) + 1 < k := by linarith
    exact_mod_cast this
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by
    have : 0 < (p:ℝ) := by linarith
    have : 0 < p := by exact_mod_cast this
    omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = m + n + 2 := ⟨k - (m + 2), by omega⟩
  refine ⟨m + n + 2, m, n, front_negative _ _ (mul_pos (by nlinarith) α0) (mul_pos (by nlinarith) β0) m n ?_⟩
  push_cast at *
  obtain rfl : β = 1 - α := by linarith
  set M : ℝ := (m:ℝ) + 1 with hM
  set N : ℝ := (n:ℝ) + 1 with hN
  have hMN : (m:ℝ) + n + 2 = M + N := by rw [hM, hN]; ring
  rw [hMN] at *
  have M0 : 0 < M := by positivity
  have N0 : 0 < N := by positivity
  have N1 : (M+N) * (1-α) / 2 ≤ N := by nlinarith
  have prod : (M+N)^2 * (α * (1-α)) / 2 ≤ M * N := by
    have := mul_le_mul hp1 N1 (by positivity) M0.le
    nlinarith
  have d : (M - (M+N) * α)^2 ≤ 1 := by
    have : 0 ≤ M - (M+N) * α := by linarith
    have : M - (M+N) * α ≤ 1 := by linarith
    nlinarith
  -- the remainder is at most `2 / ((M+N)² α β)`, and that is at most `c`
  have rem : 1 ≤ c * (M * N) := by
    have t : 32 * c ≤ α * (1-α) := by linarith
    have : (M+N)^2 * (32 * c) / 2 ≤ M * N := le_trans (by gcongr) prod
    nlinarith
  have e : 1 - (1-c) * α - (1-c) * (1-α) = c := by ring
  rw [e]
  exact near_ratio α c M N M0 N0 c0 (by linarith) (by rw [hM, hN]; linarith) d rem

end FluxWitnessP9b
