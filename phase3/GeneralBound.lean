import GeneralRun
import proofs.heat_final2

/-! Total error of the program against the exact solution of the heat equation, for any grid, any
diffusivity, any stable timesteps, and a starting profile `a cos(k y) + b`. -/

set_option autoImplicit false

namespace FluxWitnessP3
open heat_1d.FiniteGrid heat_grid_bridge heat_reference
open FluxWitnessP2 (dec Fin64)

/-- The first `K` steps depend only on the first `K` timesteps. -/
theorem evolve_congr {n : Nat} (D h : ℝ) (s t : Nat → ℝ) (v : Fin n → ℝ) (K : Nat)
    (hst : ∀ k, k < K → s k = t k) : evolve D h s v K = evolve D h t v K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [evolve]
    rw [ih (fun k hk => hst k (by omega)), hst K (by omega)]

theorem elapsed_congr (s t : Nat → ℝ) (K : Nat) (hst : ∀ k, k < K → s k = t k) :
    elapsed s K = elapsed t K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [elapsed]
    rw [ih (fun k hk => hst k (by omega)), hst K (by omega)]

/-- **Error of the program after `K` steps, on any grid of `n` cells of width `h`.**

The three parts are the error of the starting values, the error of the method in space and time,
and the rounding error. The exact solution is `a exp(-D k² t) cos(k y) + b` with `k` the first
wave number of the interval, `D` the diffusivity seen by the scheme and `t` the elapsed time. -/
theorem general_error {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (hK : (K:ℝ) ≤ 10^13)
    (p : Params d q) (st : ∀ j, j < K → Step d q (τ j)) (u : Array Float) (hs : u.size = n)
    (hf : AllFinite n u) (h k a b eps0 cap A : ℝ) (hh : 0 < h) (hk : k * ((n:ℝ) * h) = Real.pi)
    (ha : a ≠ 0) (hcap0 : 0 ≤ cap) (hcap : ∀ j, j < K → dec (τ j) ≤ cap)
    (hinit : ∀ i : Fin n, |val u i - (a * Real.cos (k * cell h i) + b)| ≤ eps0)
    (hA : |a| + |b| + eps0 ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K u).size = n ∧ AllFinite n (run d q τ K u) ∧ ∀ i : Fin n,
      |val (run d q τ K u) i -
          (a * profile (effD d q h) k (cell h i) (elapsed (fun j => dec (τ j)) K) + b)| ≤
        eps0 +
        |a| * (((effD d q h) * h^2 * k^4/12 + ((effD d q h)^2 * h^2 * k^6/12) * cap +
          ((effD d q h)^3 * k^6/6) * cap^2) * elapsed (fun j => dec (τ j)) K) +
        13 * K * A / 2^53 := by
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hD : 0 ≤ effD d q h := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  have start (i : Fin n) : |val u i| ≤ A := by
    have h1 := abs_add_le (val u i - (a * Real.cos (k * cell h i) + b))
      (a * Real.cos (k * cell h i) + b)
    rw [sub_add_cancel] at h1
    have h2 := abs_add_le (a * Real.cos (k * cell h i)) b
    have h3 : |a * Real.cos (k * cell h i)| ≤ |a| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one _)
    linarith [hinit i]
  obtain ⟨hsz, hfin, hround⟩ := run_rounding_simple τ K hK p st u hs hf h A hh start hA0 hA1
  refine ⟨hsz, hfin, fun i => ?_⟩
  -- the library bound asks for good timesteps at every index: pad with zero after step K
  obtain ⟨t, ht⟩ : ∃ t : Nat → ℝ, t = fun j => if j < K then dec (τ j) else 0 := ⟨_, rfl⟩
  have agree : ∀ j, j < K → (fun j => dec (τ j)) j = t j := by
    intro j hj
    rw [ht]
    simp [hj]
  have t0 (j : Nat) : 0 ≤ t j := by
    rw [ht]
    by_cases hj : j < K
    · simpa [hj] using (st j hj).t0
    · simp [hj]
  have tcap (j : Nat) : t j ≤ cap := by
    rw [ht]
    by_cases hj : j < K
    · simpa [hj] using hcap j hj
    · simpa [hj] using hcap0
  have tcfl (j : Nat) : 2 * effD d q h * t j ≤ h * h := by
    rw [ht]
    by_cases hj : j < K
    · simpa [hj, effD] using effective_CFL _ _ h _ hq (st j hj).stable
    · simpa [hj] using mul_self_nonneg h
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 13 * A / 2^53 := ⟨_, rfl⟩
  have hKδ : 13 * (K:ℝ) * A / 2^53 = K * δ := by rw [hδ]; ring
  obtain ⟨computed, hc⟩ : ∃ c : Nat → Fin n → ℝ, c = fun j => val (run d q τ j u) := ⟨_, rfl⟩
  have pert : |computed K i - evolve (effD d q h) h t (computed 0) K i| ≤ K * δ := by
    rw [hc, ← hKδ]
    have h1 := hround i
    rw [evolve_congr _ _ _ _ _ K agree] at h1
    exact h1
  have key := heat_final2.harness_error_bound_of_pert (effD d q h) h k a b eps0 cap
    (elapsed t K) δ t computed hh hD hk ha hcap0 t0 tcap tcfl
    (by rw [hc]; exact hinit) K i pert le_rfl
  rw [hKδ, elapsed_congr _ _ K agree]
  rw [hc] at key
  exact key

end FluxWitnessP3
