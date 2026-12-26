import WaveDecay
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Logic.Equiv.Fin.Basic

/-! Adding the errors of all waves, for coefficients of size `1/k²`.

A wave `m = q n + r` looks on the grid like a wave with number `min(r, n - r)`. So the high waves are
added in groups of `n`, and in each group only a few are not damped. -/

set_option autoImplicit false

namespace FluxWitnessP8
open heat_1d.FiniteGrid heat_reference FluxWitnessP3 FluxWitnessP4 FluxWitnessP5

/-- `∑ 1/m² = π²/6`, over `m ≥ 1`. -/
theorem zeta_sum : HasSum (fun m : Nat => 1/(m:ℝ)^2) (Real.pi^2/6) := hasSum_zeta_two

/-- `∑ 1/(q+1)²` over `q ≥ 0` is the same sum. -/
theorem zeta_shift : HasSum (fun q : Nat => 1/((q:ℝ)+1)^2) (Real.pi^2/6) := by
  have h := (hasSum_nat_add_iff' (f := fun m : Nat => 1/(m:ℝ)^2) 1).mpr zeta_sum
  simpa using h

/-- Finite parts of the sum, over the remainders `r < n`. -/
theorem residue_sum (n : Nat) (c : ℝ) (hc : 0 ≤ c) (w : Nat → ℝ) (w0 : w 0 ≤ 1)
    (h : ∀ r, 0 < r → r < n → w r ≤ c * (1/(r:ℝ)^2 + 1/((n:ℝ) - r)^2)) :
    ∑ r ∈ Finset.range n, w r ≤ 1 + c * (Real.pi^2/3) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    simp
    positivity
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have part (s : Finset Nat) : ∑ q ∈ s, 1/((q:ℝ)+1)^2 ≤ Real.pi^2/6 :=
    sum_le_hasSum s (fun q _ => by positivity) zeta_shift
  have t1 : ∑ r ∈ Finset.range k, w (r+1) ≤
      ∑ r ∈ Finset.range k, c * (1/((r:ℝ)+1)^2 + 1/(((k - 1 - r : Nat):ℝ)+1)^2) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    refine (h (r+1) (by omega) (by omega)).trans (le_of_eq ?_)
    have e : (((k - 1 - r : Nat):ℝ)+1) = ((k+1 : Nat):ℝ) - ((r+1 : Nat):ℝ) := by
      have : k - 1 - r + 1 + (r + 1) = k + 1 := by omega
      have h2 : ((k - 1 - r : Nat):ℝ) + 1 + ((r + 1 : Nat):ℝ) = ((k+1 : Nat):ℝ) := by
        exact_mod_cast this
      linarith
    rw [e]
    push_cast
    ring
  have t2 : ∑ r ∈ Finset.range k, c * (1/((r:ℝ)+1)^2 + 1/(((k - 1 - r : Nat):ℝ)+1)^2) =
      c * (∑ r ∈ Finset.range k, 1/((r:ℝ)+1)^2 + ∑ r ∈ Finset.range k, 1/((r:ℝ)+1)^2) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_range_reflect (fun r => 1/((r:ℝ)+1)^2) k]
  rw [t2] at t1
  have t3 := mul_le_mul_of_nonneg_left (add_le_add (part (Finset.range k)) (part (Finset.range k))) hc
  linarith

/-- Sums over all waves, grouped by `m = q n + r`. -/
theorem grouped_sum (n : Nat) (hn : 0 < n) (w : Nat → ℝ) (w0 : ∀ r, 0 ≤ w r) :
    HasSum (fun m : Nat => 1/(((m / n : Nat):ℝ)+1)^2 * w (m % n))
      (Real.pi^2/6 * ∑ r ∈ Finset.range n, w r) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h2 : HasSum (fun r : Fin n => w r) (∑ r : Fin n, w r) := hasSum_fintype _
  have s := zeta_shift.summable.mul_of_nonneg h2.summable (fun q => by positivity)
    (fun r => w0 r)
  have h3 : HasSum (fun x : Nat × Fin n => 1/((x.1:ℝ)+1)^2 * w x.2)
      (Real.pi^2/6 * ∑ r : Fin n, w r) := zeta_shift.mul h2 s
  rw [Fin.sum_univ_eq_sum_range] at h3
  have h4 := (Nat.divModEquiv n).hasSum_iff.mpr h3
  exact h4

/-- The number `d = min(r, n - r)` measures the damping of wave `m = q n + r`. -/
theorem sin_residue (n m : Nat) (hn : 0 < n) :
    Real.sin ((m:ℝ) * Real.pi / n)^2 = Real.sin (((m % n : Nat):ℝ) * Real.pi / n)^2 := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (m:ℝ) = n * ((m / n : Nat):ℝ) + ((m % n : Nat):ℝ) := by
    exact_mod_cast (Nat.div_add_mod m n).symm
  have join (A Q R : ℝ) (h : A = n * Q + R) :
      A * Real.pi / n = R * Real.pi / n + Q * Real.pi := by
    rw [h]
    field_simp
    ring
  rw [join _ _ _ e, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
  simp

/-- For `0 < r < n` the damping is at least that of the nearer multiple. -/
theorem residue_decay (n r : Nat) (hr : 0 < r) (hrn : r < n) (X : ℝ) (hX : 0 < X) :
    Real.exp (-(X * n^2 * Real.sin ((r:ℝ) * Real.pi / n)^2)) ≤
      1/(4 * X) * (1/(r:ℝ)^2 + 1/((n:ℝ) - r)^2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hr.trans hrn
  have r' : (0:ℝ) < r := by exact_mod_cast hr
  have s' : (0:ℝ) < (n:ℝ) - r := by
    have : (r:ℝ) < n := by exact_mod_cast hrn
    linarith
  -- sin x ≥ 2/π x near either end
  have low (d : ℝ) (d0 : 0 < d) (d1 : 2 * d ≤ n) :
      (2 * d)^2 ≤ (n:ℝ)^2 * Real.sin (d * Real.pi / n)^2 := by
    have h := Real.mul_le_sin (x := d * Real.pi / n) (by positivity) (by
      rw [div_le_div_iff₀ hn' (by norm_num)]
      nlinarith [Real.pi_pos])
    have e : 2 / Real.pi * (d * Real.pi / n) = 2 * d / n := by
      field_simp
    rw [e, div_le_iff₀ hn'] at h
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    linarith [mul_pow (Real.sin (d * Real.pi / n)) (n:ℝ) 2]
  have inv (d : ℝ) (d0 : 0 < d) (h : (2 * d)^2 ≤ (n:ℝ)^2 * Real.sin ((r:ℝ) * Real.pi / n)^2) :
      Real.exp (-(X * n^2 * Real.sin ((r:ℝ) * Real.pi / n)^2)) ≤ 1/(4 * X) * (1/d^2) := by
    obtain ⟨y, hy⟩ : ∃ y, y = X * n^2 * Real.sin ((r:ℝ) * Real.pi / n)^2 := ⟨_, rfl⟩
    have h1 : 4 * X * d^2 ≤ y := by
      rw [hy]
      nlinarith [mul_le_mul_of_nonneg_left h hX.le]
    have y0 : 0 < 4 * X * d^2 := by positivity
    have h2 := mul_exp_neg_le y
    rw [← hy, show 1/(4 * X) * (1/d^2) = 1/(4 * X * d^2) by field_simp, le_div_iff₀ y0]
    nlinarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-y)).le]
  have p1 : 0 ≤ 1/(4 * X) * (1/(r:ℝ)^2) := by positivity
  have p2 : 0 ≤ 1/(4 * X) * (1/((n:ℝ) - r)^2) := by positivity
  rw [mul_add]
  by_cases side : 2 * (r:ℝ) ≤ n
  · linarith [inv r r' (low r r' side)]
  · have h := low ((n:ℝ) - r) s' (by linarith)
    have e : ((n:ℝ) - r) * Real.pi / n = Real.pi - (r:ℝ) * Real.pi / n := by
      field_simp
    rw [e, Real.sin_pi_sub] at h
    linarith [inv _ s' h]

/-- **The sum over all waves.** `F m` stands for the gap of wave `m`. Low waves have a gap of at most
`4/3 h²/S`. High waves are only damped. With `|a_m| k_m² ≤ C` the sum is at most
`C h² (1 + L²/S)`. -/
theorem fixed_time_sum (n : Nat) (hn : 0 < n) (L S C : ℝ) (hL : 0 < L) (hS : 0 < S) (hC : 0 ≤ C)
    (a F : Nat → ℝ) (ha : ∀ m, |a m| * (waveK L m)^2 ≤ C) (F0 : ∀ m, 0 ≤ F m)
    (zero : F 0 = 0) (low : ∀ m, 2 * m ≤ n → F m ≤ 4/3 * (L/n)^2/S)
    (high : ∀ m : Nat, F m ≤
      Real.exp (-(S/(L/n)^2 * Real.sin ((m:ℝ) * Real.pi / n)^2))) :
    Summable (fun m => |a m| * F m) ∧
      ∑' m, |a m| * F m ≤ C * (1 + L^2/S) * (L/n)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have pp := Real.pi_pos
  have X0 : 0 < S/L^2 := by positivity
  obtain ⟨w, hw⟩ : ∃ w : Nat → ℝ, w = fun r : Nat =>
    Real.exp (-(S/L^2 * n^2 * Real.sin ((r:ℝ) * Real.pi / n)^2)) := ⟨_, rfl⟩
  have w0 (r : Nat) : 0 ≤ w r := by rw [hw]; exact (Real.exp_pos _).le
  have hw' (m : Nat) : F m ≤ w (m % n) := by
    refine (high m).trans (le_of_eq ?_)
    rw [hw]
    dsimp only
    rw [← sin_residue n m hn]
    congr 2
    field_simp
  have size (m : Nat) (hm : 0 < m) : |a m| ≤ C * L^2/Real.pi^2 * (1/(m:ℝ)^2) := by
    have m' : (0:ℝ) < m := by exact_mod_cast hm
    have h := ha m
    unfold waveK at h
    rw [show C * L^2/Real.pi^2 * (1/(m:ℝ)^2) = C / ((m:ℝ) * Real.pi / L)^2 by field_simp,
      le_div_iff₀ (by positivity)]
    exact h
  -- one bound for low and high waves together
  obtain ⟨lo, hlo⟩ : ∃ lo : Nat → ℝ, lo = fun m : Nat =>
    C * L^2/Real.pi^2 * (4/3 * (L/n)^2/S) * (1/(m:ℝ)^2) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi : Nat → ℝ, hi = fun m : Nat =>
    C * L^2/Real.pi^2 * (4/(n:ℝ)^2) * (1/(((m / n : Nat):ℝ)+1)^2 * w (m % n)) := ⟨_, rfl⟩
  have lo0 (m : Nat) : 0 ≤ lo m := by rw [hlo]; positivity
  have hi0 (m : Nat) : 0 ≤ hi m := by
    have := w0 (m % n)
    rw [hhi]
    positivity
  have bound (m : Nat) : |a m| * F m ≤ lo m + hi m := by
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      rw [zero, mul_zero]
      exact add_nonneg (lo0 0) (hi0 0)
    have m' : (0:ℝ) < m := by exact_mod_cast hm
    by_cases side : 2 * m ≤ n
    · have h1 := mul_le_mul (size m hm) (low m side) (F0 m) (by positivity)
      have : lo m = C * L^2/Real.pi^2 * (1/(m:ℝ)^2) * (4/3 * (L/n)^2/S) := by rw [hlo]; ring
      linarith [hi0 m]
    · have h1 := mul_le_mul (size m hm) (hw' m) (F0 m) (by positivity)
      have q1 : (n:ℝ) * (((m / n : Nat):ℝ)+1) ≤ 2 * m := by
        rcases Nat.eq_zero_or_pos (m / n) with q0 | qp
        · rw [q0]
          have : n ≤ 2 * m := by omega
          have : (n:ℝ) ≤ 2 * m := by exact_mod_cast this
          push_cast
          linarith
        · have b1 : (n:ℝ) * ((m / n : Nat):ℝ) ≤ m := by exact_mod_cast Nat.mul_div_le m n
          have b2 : (1:ℝ) ≤ ((m / n : Nat):ℝ) := by exact_mod_cast qp
          nlinarith
      have q2 : 1/(m:ℝ)^2 ≤ 4/(n:ℝ)^2 * (1/(((m / n : Nat):ℝ)+1)^2) := by
        have h := pow_le_pow_left₀ (by positivity) q1 2
        rw [show 4/(n:ℝ)^2 * (1/(((m / n : Nat):ℝ)+1)^2) = 4/((n:ℝ) * (((m / n : Nat):ℝ)+1))^2 by
          field_simp, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [mul_pow (2:ℝ) (m:ℝ) 2]
      have h2 := mul_le_mul_of_nonneg_left q2 (show 0 ≤ C * L^2/Real.pi^2 by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (w0 (m % n))
      have : hi m = C * L^2/Real.pi^2 * (4/(n:ℝ)^2 * (1/(((m / n : Nat):ℝ)+1)^2)) * w (m % n) := by
        rw [hhi]
        ring
      linarith [lo0 m]
  have s1 : HasSum lo (C * L^2/Real.pi^2 * (4/3 * (L/n)^2/S) * (Real.pi^2/6)) := by
    rw [hlo]
    exact zeta_sum.mul_left _
  have s2 : HasSum hi (C * L^2/Real.pi^2 * (4/(n:ℝ)^2) *
      (Real.pi^2/6 * ∑ r ∈ Finset.range n, w r)) := by
    rw [hhi]
    exact (grouped_sum n hn w w0).mul_left _
  have s3 := s1.add s2
  have sm : Summable (fun m => |a m| * F m) :=
    Summable.of_nonneg_of_le (fun m => mul_nonneg (abs_nonneg _) (F0 m)) bound s3.summable
  refine ⟨sm, (hasSum_le bound sm.hasSum s3).trans ?_⟩
  have total := residue_sum n (1/(4 * (S/L^2))) (by positivity) w (by rw [hw]; simp)
    (fun r r0 rn => by rw [hw]; exact residue_decay n r r0 rn _ X0)
  have e1 : C * L^2/Real.pi^2 * (4/3 * (L/n)^2/S) * (Real.pi^2/6) =
      2/9 * (C * (L/n)^2 * (L^2/S)) := by
    field_simp
    ring
  have t2 := mul_le_mul_of_nonneg_left total
    (show 0 ≤ C * L^2/Real.pi^2 * (4/(n:ℝ)^2) * (Real.pi^2/6) by positivity)
  have e2 : C * L^2/Real.pi^2 * (4/(n:ℝ)^2) * (Real.pi^2/6) * (1 + 1/(4 * (S/L^2)) * (Real.pi^2/3)) =
      2/3 * (C * (L/n)^2) + Real.pi^2/18 * (C * (L/n)^2 * (L^2/S)) := by
    field_simp
    ring
  have p : Real.pi^2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have z1 : 0 ≤ C * (L/n)^2 := by positivity
  have z2 : 0 ≤ C * (L/n)^2 * (L^2/S) := by positivity
  have t3 := mul_le_mul_of_nonneg_right p z2
  rw [e2] at t2
  rw [e1]
  nlinarith

end FluxWitnessP8
