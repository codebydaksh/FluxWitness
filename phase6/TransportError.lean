import TransportRounding
import TransportExact

/-! Total error of the transport solver, from the general theorem. -/

set_option autoImplicit false

namespace FluxWitnessP6
open heat_grid_bridge FluxWitnessP3
open FluxWitnessP2 (dec Fin64)

/-- Sum of the stored Courant numbers. Times the cell width, this is the distance travelled. -/
noncomputable def shift (c : Nat → Float) (k : Nat) : ℝ := ∑ j ∈ Finset.range k, dec (c j)

/-- The left neighbour of a periodic profile. -/
theorem prev_value {n : Nat} (f : ℝ → ℝ) (L s : ℝ) (per : ∀ x, f (x + L) = f x) (i : Fin n) :
    f (cell (L/n) (prev i) - s) = f (cell (L/n) i - s - L/n) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cell prev
  by_cases h : i.val = 0
  · have e : (i.val + n - 1) % n = n - 1 := by
      rw [h, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [e]
    rw [Nat.cast_sub (by omega), h]
    refine (congrArg f ?_).trans (per _)
    push_cast
    field_simp
    ring
  · have e : (i.val + n - 1) % n = i.val - 1 := by
      rw [show i.val + n - 1 = i.val - 1 + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [e]
    rw [Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring

/-- **Total error of the transport solver.**

`f` is any periodic `C²` starting profile. `B1` and `B2` bound `|f'|` and `|f''|`. The four parts are
the starting values, the scheme, the gap between the stored and the intended distance `a T`, and
rounding. `E` is the sum of the first two. -/
theorem transport_error {n : Nat} (c : Nat → Float) (K : Nat) (hK : (K:ℝ) ≤ 10^13)
    (hc : ∀ k, k < K → Courant (c k)) (u : Array Float) (hs : u.size = n) (hfin : AllFinite n u)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (L a T A B1 B2 eps0 : ℝ) (per : ∀ x, f (x + L) = f x)
    (hA : ∀ x, |f x| ≤ A) (hB1 : ∀ x, |deriv f x| ≤ B1) (hB2 : ∀ x, |deriv (deriv f) x| ≤ B2)
    (he0 : 0 ≤ eps0) (hinit : ∀ i : Fin n, |val u i - f (cell (L/n) i)| ≤ eps0) (E : ℝ)
    (hE : E = eps0 + (L/n)^2 * B2/2 * ∑ k ∈ Finset.range K, dec (c k) * (1 - dec (c k)))
    (hA0 : 1/2^100 ≤ A) (hA1 : A + E ≤ 2^99) :
    (transportRun c K u).size = n ∧ AllFinite n (transportRun c K u) ∧ ∀ i : Fin n,
      |val (transportRun c K u) i - moved f a (cell (L/n) i) T| ≤
        E + B1 * |L/n * shift c K - a * T| + 12 * K * (A + E) / 2^53 := by
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA0
  have B20 : 0 ≤ B2 := (abs_nonneg _).trans (hB2 0)
  obtain ⟨δ, hδ⟩ : ∃ δ : Nat → ℝ, δ = fun k => if k < K then
    dec (c k) * (1 - dec (c k)) * ((L/n)^2 * B2/2) else 0 := ⟨_, rfl⟩
  have δ0 (k : Nat) : 0 ≤ δ k := by
    rw [hδ]
    dsimp only
    split_ifs with h
    · exact mul_nonneg (mul_nonneg (hc k h).c0 (sub_nonneg.mpr (hc k h).c1)) (by positivity)
    · exact le_rfl
  have sumδ : eps0 + ∑ j ∈ Finset.range K, δ j = E := by
    rw [hE, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hδ]
    dsimp only
    rw [ite_eq_left (Finset.mem_range.mp hj)]
    ring
  have E0 : 0 ≤ E := by
    rw [← sumδ]
    exact add_nonneg he0 (Finset.sum_nonneg fun j _ => δ0 j)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (A + E) := ⟨_, rfl⟩
  have M0 : 1/2^100 ≤ M := by linarith
  have M1 : M ≤ 2^100 := by
    have : (2:ℝ) * 2^99 = 2^100 := by norm_num
    linarith
  have ε0 : (0:ℝ) ≤ 6 * (1/2^53 * M) := by
    have : 0 ≤ M := by linarith
    positivity
  have total : K * (6 * (1/2^53 * M)) = 12 * K * (A + E) / 2^53 := by
    rw [hM]
    ring
  have fits : 12 * K * (A + E) / 2^53 ≤ A + E := by
    rw [div_le_iff₀ (by positivity)]
    have : (12:ℝ) * 10^13 ≤ 2^53 := by norm_num
    have h1 : 12 * (K:ℝ) ≤ 2^53 := by linarith
    nlinarith
  have main := total_error (n := n) (fun k => transportStep (c k)) (fun k => upwindExact (dec (c k)))
    (fun k i => f (cell (L/n) i - L/n * shift c k)) K A M 1 (6 * (1/2^53 * M)) eps0 δ le_rfl ε0 he0
    δ0 (fun k hk v hv fv bv => transport_step (hc k hk) M M0 M1 v hv fv bv)
    (fun k hk v v' e _ _ h i => upwind_stable _ (hc k hk).c0 (hc k hk).c1 v v' e h i)
    (fun k hk i => by
      have h1 := upwind_consistent f hf B2 hB2 (dec (c k)) (L/n)
        (cell (L/n) i - L/n * shift c k) (hc k hk).c0 (hc k hk).c1
      unfold upwindExact
      dsimp only
      rw [prev_value f L _ per i]
      have e : cell (L/n) i - L/n * shift c (k+1) =
          cell (L/n) i - L/n * shift c k - dec (c k) * (L/n) := by
        unfold shift
        rw [Finset.sum_range_succ]
        ring
      rw [e, hδ]
      dsimp only
      rw [ite_eq_left hk]
      exact h1)
    (fun k _ i => hA _) u hs hfin (fun i => by simpa [shift] using hinit i)
    (by
      rw [one_pow, one_mul, sumδ, total, hM]
      linarith) K le_rfl
  have same (k : Nat) : iter (fun k => transportStep (c k)) k u = transportRun c k u := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iter, transportRun, ih]
  rw [same, one_pow, one_mul, sumδ, total] at main
  obtain ⟨m1, m2, m3⟩ := main
  refine ⟨m1, m2, fun i => ?_⟩
  have move : |f (cell (L/n) i - L/n * shift c K) - moved f a (cell (L/n) i) T| ≤
      B1 * |L/n * shift c K - a * T| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := f) (s := Set.univ) (C := B1)
      (fun x _ => hf.differentiable (by norm_num) x) (fun x _ => hB1 x) convex_univ
      (Set.mem_univ (cell (L/n) i - a * T)) (Set.mem_univ (cell (L/n) i - L/n * shift c K))
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    unfold moved
    refine h.trans (le_of_eq ?_)
    rw [show cell (L/n) i - L/n * shift c K - (cell (L/n) i - a * T) =
      -(L/n * shift c K - a * T) by ring, abs_neg]
  have t := abs_sub_le (val (transportRun c K u) i) (f (cell (L/n) i - L/n * shift c K))
    (moved f a (cell (L/n) i) T)
  linarith [m3 i]

/-- The scheme part is first order: at most `h B2 / 2` times the distance travelled. -/
theorem transport_first_order (c : Nat → Float) (K : Nat) (hc : ∀ k, k < K → Courant (c k))
    (h B2 : ℝ) (hB : 0 ≤ B2) :
    h^2 * B2/2 * ∑ k ∈ Finset.range K, dec (c k) * (1 - dec (c k)) ≤ h * B2/2 * (h * shift c K) := by
  have s : ∑ k ∈ Finset.range K, dec (c k) * (1 - dec (c k)) ≤ shift c K :=
    Finset.sum_le_sum fun k hk => by
      have h1 := hc k (Finset.mem_range.mp hk)
      exact mul_le_of_le_one_right h1.c0 (by linarith [h1.c0])
  refine (mul_le_mul_of_nonneg_left s (by positivity)).trans (le_of_eq (by ring))

end FluxWitnessP6
