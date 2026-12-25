import GeneralBound
import SolverRun

/-! The 400-cell run of Phase 2, obtained again from the general theorem.

This checks that the hypotheses of `general_error` can all be met, and that nothing was lost:
the constant is the same `7.05 × 10⁻⁹`. -/

set_option autoImplicit false

namespace FluxWitnessP3
open heat_1d.FiniteGrid heat_grid_bridge heat_reference heat_rounding FluxWitness400
open FluxWitnessP2 (dec Fin64 startValues exactSolution)

/-- The Phase 2 solver is the general solver with diffusivity `0.01`. -/
theorem solve_eq_run (u : Array Float) :
    _root_.solve u = run 0.01 (_root_.dx * _root_.dx) (fun _ => _root_.dt) _root_.steps u := by
  have h (k : Nat) : Nat.repeat (_root_.heun _root_.dt (_root_.dx * _root_.dx)) k u =
      run 0.01 (_root_.dx * _root_.dx) (fun _ => _root_.dt) k u := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change _root_.heun _root_.dt (_root_.dx * _root_.dx) (Nat.repeat _ k u) =
        heun 0.01 _root_.dt (_root_.dx * _root_.dx) _
      rw [ih]
      rfl
  exact h _

theorem params400 : Params 0.01 (_root_.dx * _root_.dx) where
  fd := FluxWitnessP2.diffusivity_ok.1
  fq := FluxWitnessP2.dxsq_ok.1
  d0 := by rw [FluxWitnessP2.diffusivity_ok.2]; norm_num [storedD]
  d1 := by rw [FluxWitnessP2.diffusivity_ok.2]; norm_num [storedD]
  q0 := by rw [FluxWitnessP2.dxsq_ok.2]; norm_num [storedQ]
  q1 := by rw [FluxWitnessP2.dxsq_ok.2]; norm_num [storedQ]

theorem step400 : Step 0.01 (_root_.dx * _root_.dx) _root_.dt where
  ft := FluxWitnessP2.dt_ok.1
  t0 := by rw [FluxWitnessP2.dt_ok.2]; norm_num [stepTime]
  t1 := by rw [FluxWitnessP2.dt_ok.2]; norm_num [stepTime]
  stable := by
    rw [FluxWitnessP2.dt_ok.2, FluxWitnessP2.diffusivity_ok.2, FluxWitnessP2.dxsq_ok.2]
    norm_num [stepTime, storedD, storedQ]

theorem effD400 : effD 0.01 (_root_.dx * _root_.dx) spacing = modelD := by
  unfold effD modelD
  rw [FluxWitnessP2.diffusivity_ok.2, FluxWitnessP2.dxsq_ok.2, coefficient_agrees]

theorem phase400 (i : Fin 400) :
    waveNumber * cell spacing i = Real.pi * (2 * (i.val : ℝ) + 1) / 800 := by
  unfold waveNumber cell spacing
  ring

/-- Size of the method error for this grid. -/
theorem method400 : (modelD * spacing^2 * waveNumber^4/12 +
    (modelD^2 * spacing^2 * waveNumber^6/12) * stepTime +
    (modelD^3 * waveNumber^6/6) * stepTime^2) * (223 * stepTime) ≤ 14095 / 10^12 := by
  have hpi : Real.pi < 31416/10000 := by
    have h := Real.pi_lt_d4
    norm_num at h ⊢
    linarith
  have k0 : 0 ≤ waveNumber := by
    unfold waveNumber spacing
    positivity
  have k1 : waveNumber ≤ 52361/100000 := by
    unfold waveNumber
    rw [div_le_iff₀ (by norm_num [spacing])]
    have h : (31416/10000 : ℝ) ≤ 52361/100000 * (400 * spacing) := by norm_num [spacing]
    linarith
  have D0 : 0 ≤ modelD := by
    rw [modelD, coefficient_agrees]
    norm_num [effectiveDiffusivity, storedD, storedQ, spacing]
  have D1 : modelD ≤ 100000000000000011/10000000000000000000 := by
    rw [modelD, coefficient_agrees]
    norm_num [effectiveDiffusivity, storedD, storedQ, spacing]
  have t0 : 0 ≤ stepTime := by norm_num [stepTime]
  have t1 : stepTime ≤ 44843049327354261/10000000000000000000 := by norm_num [stepTime]
  have h0 : 0 ≤ spacing := by norm_num [spacing]
  have h1 : spacing ≤ 3/200 := by norm_num [spacing]
  calc _ ≤ (100000000000000011/10000000000000000000 * (3/200:ℝ)^2 * (52361/100000)^4/12 +
        ((100000000000000011/10000000000000000000)^2 * (3/200:ℝ)^2 * (52361/100000)^6/12) *
          (44843049327354261/10000000000000000000) +
        ((100000000000000011/10000000000000000000)^3 * (52361/100000:ℝ)^6/6) *
          (44843049327354261/10000000000000000000)^2) *
        (223 * (44843049327354261/10000000000000000000)) := by gcongr
    _ ≤ _ := by norm_num

/-- **The Phase 2 theorem as a special case of the general one.** -/
theorem stored_run_from_general :
    (_root_.solve startValues).size = 400 ∧ AllFinite 400 (_root_.solve startValues) ∧
      ∀ i : Fin 400, |val (_root_.solve startValues) i -
        exactSolution (((i.val : ℝ) + 1/2) * (6/400)) 1| ≤ 705 / 100000000000 := by
  have hinit (i : Fin 400) :
      |val startValues i - (1/2 * Real.cos (waveNumber * cell spacing i) + 1)| ≤ 1/10^15 := by
    rw [phase400]
    have h := FluxWitnessP2.startValues_cosine i
    unfold initialBudgetWide at h
    exact h.trans (by norm_num)
  obtain ⟨hsz, hfin, herr⟩ := general_error (n := 400) (fun _ => _root_.dt) 223 (by norm_num)
    params400 (fun _ _ => step400) startValues FluxWitnessP2.startValues_size
    FluxWitnessP2.startValues_finite spacing waveNumber (1/2) 1 (1/10^15) stepTime (151/100)
    (by norm_num [spacing])
    (by have h : (400 * spacing : ℝ) ≠ 0 := by norm_num [spacing]
        unfold waveNumber
        push_cast
        exact div_mul_cancel₀ _ h)
    (by norm_num) (by norm_num [stepTime]) (fun _ _ => FluxWitnessP2.dt_ok.2.le) hinit
    (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2), abs_one]; norm_num)
    (by norm_num) (by norm_num)
  rw [solve_eq_run, FluxWitnessP2.steps_eq]
  refine ⟨hsz, hfin, fun i => ?_⟩
  have h1 := herr i
  have ht : elapsed (fun _ => dec _root_.dt) 223 = 223 * stepTime := by
    rw [heat_benchmark.elapsed_const, FluxWitnessP2.dt_ok.2]
    norm_num
  rw [ht, effD400, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at h1
  have h2 := FluxWitnessNominal.profile_gap i
  rw [FluxWitnessP2.nominalCell_eq] at h2
  have h3 := abs_add_le (val (run 0.01 (_root_.dx * _root_.dx) (fun _ => _root_.dt) 223
      startValues) i - (1/2 * profile modelD waveNumber (cell spacing i) (223 * stepTime) + 1))
    ((1/2 * profile modelD waveNumber (cell spacing i) (223 * stepTime) + 1) -
      exactSolution (((i.val : ℝ) + 1/2) * (6/400)) 1)
  rw [sub_add_sub_cancel] at h3
  have h4 := method400
  push_cast at h1
  norm_num at h1 h2 h4 ⊢
  linarith

end FluxWitnessP3
