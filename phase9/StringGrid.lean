import WaveKernel

/-! A string with fixed ends as part of an infinite line: values are continued oddly about both ends.
So the stability theorem on the line also holds for the string. -/

set_option autoImplicit false

namespace FluxWitnessP9

/-- Odd continuation of the values at the points `0, …, N`. -/
def oddExt (N : ℕ) (v : ℕ → ℝ) (j : ℤ) : ℝ :=
  if j % (2 * N) ≤ N then v (j % (2 * N)).toNat else -v (2 * N - j % (2 * N)).toNat

theorem oddExt_bound (N : ℕ) (hN : 0 < N) (v : ℕ → ℝ) (B : ℝ) (h : ∀ m, m ≤ N → |v m| ≤ B) (j : ℤ) :
    |oddExt N v j| ≤ B := by
  have r0 := Int.emod_nonneg j (by omega : (2 * N : ℤ) ≠ 0)
  have r1 := Int.emod_lt_of_pos j (by omega : (0:ℤ) < 2 * N)
  unfold oddExt
  split_ifs with c
  · exact h _ (by omega)
  · rw [abs_neg]
    exact h _ (by omega)

/-- The continuation of a step is the step of the continuation. -/
theorem oddExt_step (N : ℕ) (hN : 2 ≤ N) (a : ℝ) (z u p ρ : ℕ → ℝ) (z0 : z 0 = 0) (zN : z N = 0)
    (u0 : u 0 = 0) (uN : u N = 0) (p0 : p 0 = 0) (pN : p N = 0) (r0 : ρ 0 = 0) (rN : ρ N = 0)
    (step : ∀ m, 0 < m → m < N →
      z m = 2 * (1 - a) * u m + a * (u (m+1) + u (m-1)) - p m + ρ m) (j : ℤ) :
    oddExt N z j = spread a (oddExt N u) j - oddExt N p j + oddExt N ρ j := by
  have a0 := Int.emod_nonneg j (by omega : (2 * N : ℤ) ≠ 0)
  have a1 := Int.emod_lt_of_pos j (by omega : (0:ℤ) < 2 * N)
  have up : (j + 1) % (2 * N : ℤ) = (j % (2 * N) + 1) % (2 * N) := (Int.emod_add_emod _ _ _).symm
  have down : (j - 1) % (2 * N : ℤ) = (j % (2 * N) - 1) % (2 * N) := (Int.emod_sub_emod _ _ _).symm
  unfold spread oddExt
  rw [up, down]
  generalize j % (2 * N : ℤ) = r at a0 a1 ⊢
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, r = m := ⟨r.toNat, by omega⟩
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · -- the left end
    subst h0
    have e1 : (((0:ℕ):ℤ) + 1) % (2 * N) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : (((0:ℕ):ℤ) - 1) % (2 * N) = 2 * N - 1 := by
      rw [show ((0:ℕ):ℤ) - 1 = (2 * N - 1) + (2 * N) * (-1) by push_cast; ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e1, e2, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
    rw [show ((0:ℕ):ℤ).toNat = 0 by omega, show (1:ℤ).toNat = 1 by omega,
      show (2 * (N:ℤ) - (2 * N - 1)).toNat = 1 by omega, z0, u0, p0, r0]
    ring
  have e2 : ((m:ℤ) - 1) % (2 * N) = ((m-1 : ℕ) : ℤ) := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [e2]
  by_cases last : m + 1 = 2 * N
  · -- just before a full period
    have e1 : ((m:ℤ) + 1) % (2 * N) = 0 := by
      rw [show (m:ℤ) + 1 = 2 * N by omega]
      exact Int.emod_self
    have s := step 1 (by omega) (by omega)
    rw [e1]
    have C0 : ¬ ((m:ℤ) ≤ N) := by omega
    have C1 : (0:ℤ) ≤ N := by omega
    have two : (if ((m-1 : ℕ) : ℤ) ≤ N then u (((m-1 : ℕ) : ℤ)).toNat
        else -u (2 * (N:ℤ) - ((m-1 : ℕ):ℤ)).toNat) = -u (1+1) := by
      split_ifs with c
      · have hN2 : N = 1 + 1 := by omega
        rw [show (((m-1 : ℕ) : ℤ)).toNat = N by omega, ← hN2, uN, neg_zero]
      · rw [show (2 * (N:ℤ) - ((m-1 : ℕ):ℤ)).toNat = 1 + 1 by omega]
    rw [two]
    simp only [ite_eq_right C0, ite_eq_left C1]
    rw [show (2 * (N:ℤ) - (m:ℤ)).toNat = 1 by omega, show (0:ℤ).toNat = 0 by omega, s, u0]
    norm_num
    ring
  have e1 : ((m:ℤ) + 1) % (2 * N) = ((m+1 : ℕ):ℤ) := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [e1]
  rcases lt_trichotomy m N with c | c | c
  · -- inside
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [Int.toNat_natCast]
    exact step m h0 c
  · -- the right end
    subst c
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [Int.toNat_natCast]
    rw [show (2 * (m:ℤ) - ((m+1 : ℕ):ℤ)).toNat = m - 1 by omega, zN, uN, pN, rN]
    ring
  · -- the mirrored part
    have s := step (2*N-m) (by omega) (by omega)
    have C0 : ¬ ((m:ℤ) ≤ N) := by omega
    have C1 : ¬ (((m+1 : ℕ):ℤ) ≤ N) := by omega
    have near : (if ((m-1 : ℕ) : ℤ) ≤ N then u (((m-1 : ℕ) : ℤ)).toNat
        else -u (2 * (N:ℤ) - ((m-1 : ℕ):ℤ)).toNat) = -u (2*N-m+1) := by
      split_ifs with d
      · rw [show (((m-1 : ℕ) : ℤ)).toNat = N by omega, show 2*N-m+1 = N by omega, uN, neg_zero]
      · rw [show (2 * (N:ℤ) - ((m-1 : ℕ):ℤ)).toNat = 2*N-m+1 by omega]
    rw [near]
    simp only [ite_eq_right C0, ite_eq_right C1]
    rw [show (2 * (N:ℤ) - (m:ℤ)).toNat = 2*N-m by omega,
      show (2 * (N:ℤ) - ((m+1 : ℕ):ℤ)).toNat = 2*N-m-1 by omega, s]
    ring

/-- **Stability of the string.** `d k m` is the error at point `m` after `k` steps, and each step adds at
most `F`. -/
theorem string_stable (N : ℕ) (hN : 2 ≤ N) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (d ρ : ℕ → ℕ → ℝ)
    (E0 E1 F : ℝ) (K : ℕ) (F0 : 0 ≤ F) (left : ∀ k, k ≤ K + 1 → d k 0 = 0)
    (right : ∀ k, k ≤ K + 1 → d k N = 0)
    (step : ∀ k, k < K → ∀ m, 0 < m → m < N →
      d (k+2) m = 2 * (1 - a) * d (k+1) m + a * (d (k+1) (m+1) + d (k+1) (m-1)) - d k m + ρ k m)
    (h0 : ∀ m, m ≤ N → |d 0 m| ≤ E0) (h1 : ∀ m, m ≤ N → |d 1 m| ≤ E1)
    (hf : ∀ k, k < K → ∀ m, 0 < m → m < N → |ρ k m| ≤ F) (m : ℕ) (hm : m ≤ N) :
    |d (K+1) m| ≤ (K+1) * E1 + K * E0 + K * (K+1) / 2 * F := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ → ℝ, σ = fun k m => if m = 0 ∨ m = N then 0 else ρ k m := ⟨_, rfl⟩
  have h := wave_stable a a0 a1 (fun k => oddExt N (d k)) (fun k => oddExt N (σ k)) E0 E1 F K
    (fun k hk j => oddExt_step N hN a _ _ _ _ (left _ (by omega)) (right _ (by omega))
      (left _ (by omega)) (right _ (by omega)) (left _ (by omega)) (right _ (by omega))
      (by rw [hσ]; simp) (by rw [hσ]; simp) (fun m m0 m1 => by
        rw [step k hk m m0 m1, hσ]
        dsimp only
        rw [ite_eq_right (by omega)]) j)
    (oddExt_bound N (by omega) _ _ h0) (oddExt_bound N (by omega) _ _ h1)
    (fun k hk j => oddExt_bound N (by omega) _ _ (fun m hm => by
      rw [hσ]
      dsimp only
      split_ifs with c
      · rw [abs_zero]
        exact F0
      · exact hf k hk m (by omega) (by omega)) j) (m:ℤ)
  have e : oddExt N (d (K+1)) m = d (K+1) m := by
    unfold oddExt
    rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left (by omega), Int.toNat_natCast]
  rwa [e] at h

end FluxWitnessP9
