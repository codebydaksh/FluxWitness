import ErrorCore

/-! The heat solver as a case of the general theorem.

Here the "exact solution" is the same scheme in exact arithmetic, so there is no consistency error
and the general theorem gives the rounding error. This is `run_rounding` of Phase 3 again. -/

set_option autoImplicit false

namespace FluxWitnessP6
open heat_1d.FiniteGrid FluxWitnessP3
open FluxWitnessP2 (dec Fin64)

theorem iter_heat (d q : Float) (τ : Nat → Float) (u : Array Float) (k : Nat) :
    iter (fun k => FluxWitnessP3.heun d (τ k) q) k u = run d q τ k u := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [iter, run, ih]

theorem heat_rounding_again {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (p : Params d q)
    (st : ∀ k, k < K → Step d q (τ k)) (u : Array Float) (hs : u.size = n) (hf : AllFinite n u)
    (h A M : ℝ) (hh : 0 < h) (hA : ∀ i : Fin n, |val u i| ≤ A)
    (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2 ^ 100) (margin : A + K * (12 * (1/2^53 * M)) ≤ M) :
    ∀ k, k ≤ K → (run d q τ k u).size = n ∧ AllFinite n (run d q τ k u) ∧
      ∀ i : Fin n, |val (run d q τ k u) i -
          evolve (effD d q h) h (fun j => dec (τ j)) (val u) k i| ≤ k * (12 * (1/2^53 * M)) := by
  have M0 : (0:ℝ) ≤ M := le_trans (by positivity) hM0
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hD : 0 ≤ effD d q h := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  have cfl (k : Nat) (hk : k < K) : 2 * effD d q h * dec (τ k) ≤ h * h :=
    effective_CFL _ _ _ _ hq (st k hk).stable
  have range (k : Nat) (hk : k ≤ K) :
      Bounded (-A) A (evolve (effD d q h) h (fun j => dec (τ j)) (val (n := n) u) k) := by
    induction k with
    | zero => exact fun i => abs_le.mp (hA i)
    | succ k ih =>
      exact heun_bounded _ _ _ _ _ _ hh hD (st k (by omega)).t0 (cfl k (by omega)) (ih (by omega))
  have main := total_error (n := n) (fun k => FluxWitnessP3.heun d (τ k) q)
    (fun k v => heat_1d.FiniteGrid.heun (effD d q h) (dec (τ k)) h v)
    (fun k => evolve (effD d q h) h (fun j => dec (τ j)) (val u) k) K A M 1
    (12 * (1/2^53 * M)) 0 (fun _ => 0) le_rfl (by positivity) le_rfl (fun _ => le_rfl)
    (fun k hk v hv fv bv => by
      obtain ⟨f1, f2⟩ := heun_float p (st k hk) hM0 hM1 v hv fv bv
      refine ⟨(heun_size _ _ _ _).trans hv, f1, fun i => ?_⟩
      have h1 := heun_rounding (setting p (st k hk) hM0) (val v) bv Rd_idem
        (fun j => FluxWitnessP2.rep _ (fv j)) Rd_half i
      rw [storedHeun_eq _ _ h _ _ hh.ne' hq.ne'] at h1
      rw [f2 i]
      exact h1)
    (fun k hk v v' e _ _ he i => by
      rw [one_mul]
      exact abs_le.mpr (heun_difference_bounded _ _ h e v v' hh hD (st k hk).t0 (cfl k hk)
        (fun j => abs_le.mp (he j)) i))
    (fun k _ i => by simp [evolve])
    (fun k hk i => abs_le.mpr (range k hk i)) u hs hf (fun i => by simp [evolve])
    (by simpa using margin)
  intro k hk
  have := main k hk
  rw [iter_heat] at this
  simpa using this

end FluxWitnessP6
