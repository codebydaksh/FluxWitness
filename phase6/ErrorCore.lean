import GeneralRun

/-! Total error of a time-stepping program, for any equation.

The theorem knows nothing about the equation. It takes four facts about one step:
rounding, stability, consistency with the exact solution, and the size of the exact solution.
It gives the error after `K` steps, and that every value stays finite. -/

set_option autoImplicit false

namespace FluxWitnessP6
open FluxWitnessP3 (val AllFinite)

/-- `K` steps of a program. Step `k` may depend on `k`. -/
def iter (P : Nat → Array Float → Array Float) : Nat → Array Float → Array Float
  | 0, u => u
  | k+1, u => P k (iter P k u)

/-- **Rounding + stability + consistency give the total error.**

* `P k` is step `k` of the program, `S k` the same step in exact arithmetic.
* `w k` is the exact solution on the grid after `k` steps, of size at most `A`.
* One step rounds by at most `ε` on data of size at most `M`.
* `S k` enlarges a distance by at most the factor `G`. `G = 1` for schemes that do not amplify.
* `S k` applied to the exact solution misses the next exact value by at most `δ k`. -/
theorem total_error {n : Nat} (P : Nat → Array Float → Array Float)
    (S : Nat → (Fin n → ℝ) → Fin n → ℝ) (w : Nat → Fin n → ℝ) (K : Nat) (A M G ε e0 : ℝ)
    (δ : Nat → ℝ) (hG : 1 ≤ G) (hε : 0 ≤ ε) (he0 : 0 ≤ e0) (hδ : ∀ k, 0 ≤ δ k)
    (rounding : ∀ k, k < K → ∀ u : Array Float, u.size = n → AllFinite n u →
      (∀ i : Fin n, |val u i| ≤ M) → (P k u).size = n ∧ AllFinite n (P k u) ∧
        ∀ i : Fin n, |val (P k u) i - S k (val u) i| ≤ ε)
    (stability : ∀ k, k < K → ∀ (v v' : Fin n → ℝ) (e : ℝ), (∀ i, |v i| ≤ M) → (∀ i, |v' i| ≤ M) →
      (∀ i, |v i - v' i| ≤ e) → ∀ i, |S k v i - S k v' i| ≤ G * e)
    (consistency : ∀ k, k < K → ∀ i, |S k (w k) i - w (k+1) i| ≤ δ k)
    (size : ∀ k, k ≤ K → ∀ i, |w k i| ≤ A)
    (u : Array Float) (hs : u.size = n) (hf : AllFinite n u)
    (start : ∀ i : Fin n, |val u i - w 0 i| ≤ e0)
    (margin : A + G^K * (e0 + ∑ j ∈ Finset.range K, δ j + K * ε) ≤ M) :
    ∀ k, k ≤ K → (iter P k u).size = n ∧ AllFinite n (iter P k u) ∧
      ∀ i : Fin n, |val (iter P k u) i - w k i| ≤
        G^k * (e0 + ∑ j ∈ Finset.range k, δ j + k * ε) := by
  have G0 : 0 ≤ G := by linarith
  have sum0 (k : Nat) : 0 ≤ ∑ j ∈ Finset.range k, δ j := Finset.sum_nonneg fun j _ => hδ j
  have mono (k : Nat) (hk : k ≤ K) : G^k * (e0 + ∑ j ∈ Finset.range k, δ j + k * ε) ≤
      G^K * (e0 + ∑ j ∈ Finset.range K, δ j + K * ε) := by
    have h1 : ∑ j ∈ Finset.range k, δ j ≤ ∑ j ∈ Finset.range K, δ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ => hδ j
    have h2 : (k:ℝ) * ε ≤ K * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε
    have h3 := sum0 k
    exact mul_le_mul (pow_le_pow_right₀ hG hk) (by linarith) (by positivity) (by positivity)
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hs, hf, fun i => by simpa [iter] using start i⟩
  | succ k ih =>
    intro hk
    obtain ⟨hsz, hfin, herr⟩ := ih (by omega)
    have big := mono k (by omega)
    have E0 : 0 ≤ G^k * (e0 + ∑ j ∈ Finset.range k, δ j + k * ε) := by
      have := sum0 k
      positivity
    have hv (i : Fin n) : |val (iter P k u) i| ≤ M := by
      have h1 := abs_add_le (val (iter P k u) i - w k i) (w k i)
      rw [sub_add_cancel] at h1
      linarith [herr i, size k (by omega) i]
    have hw (i : Fin n) : |w k i| ≤ M := by linarith [size k (by omega) i]
    obtain ⟨r1, r2, r3⟩ := rounding k (by omega) _ hsz hfin hv
    refine ⟨r1, r2, fun i => ?_⟩
    have s1 := stability k (by omega) _ _ _ hv hw herr i
    have c1 := consistency k (by omega) i
    have t1 := abs_add_le (val (P k (iter P k u)) i - S k (val (iter P k u)) i)
      (S k (val (iter P k u)) i - S k (w k) i)
    have t2 := abs_add_le (val (P k (iter P k u)) i - S k (w k) i) (S k (w k) i - w (k+1) i)
    rw [sub_add_sub_cancel] at t1 t2
    have p1 : 1 ≤ G^(k+1) := one_le_pow₀ hG
    have grow : ε + δ k ≤ G^(k+1) * (ε + δ k) :=
      le_mul_of_one_le_left (add_nonneg hε (hδ k)) p1
    have e : G^(k+1) * (e0 + ∑ j ∈ Finset.range (k+1), δ j + ((k+1 : Nat):ℝ) * ε) =
        G * (G^k * (e0 + ∑ j ∈ Finset.range k, δ j + k * ε)) + G^(k+1) * (ε + δ k) := by
      rw [Finset.sum_range_succ]
      push_cast
      ring
    change |val (P k (iter P k u)) i - w (k+1) i| ≤ _
    rw [e]
    linarith [r3 i]

/-- One rounding of a number of size at most `X`. -/
theorem round_le (x X : ℝ) (h : |x| ≤ X) :
    |FluxWitnessP3.Rd x - x| ≤ 1/2^53 * X + 1/2^500 :=
  (FluxWitnessP3.Rd_law x).trans (by
    have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 1/2^53)
    linarith)

end FluxWitnessP6
