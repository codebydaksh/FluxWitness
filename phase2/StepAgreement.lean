import HeatSolver
import FloatBridge
import C2DecodedStep

/-! One step of the Lean solver, decoded, is the interpreted step of RC2.

`heun` below is the function in `HeatSolver.lean` that runs. The only hypotheses are the size of
the array, finite cells of magnitude at most 2, and a finite timestep of magnitude at most 9/2000.
Every intermediate result is proved finite. -/

set_option autoImplicit false

namespace FluxWitnessP2
open heat_rounding heat_1d.FiniteGrid
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.FloatFormat
open FluxWitnessR1 (asLib)

theorem two_ok : Fin64 (2.0 : Float) ∧ dec (2.0 : Float) = 2 := by
  have h : Model.toDyadic? (asLib (2.0 : Float)) = some
      { negative := false, significand := 4503599627370496, exponent := -51 } := by rfl
  refine ⟨by unfold Fin64; rfl, ?_⟩
  unfold dec
  rw [Model.toReal_eq, h]
  norm_num [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand]

theorem half_ok : Fin64 (0.5 : Float) ∧ dec (0.5 : Float) = 1 / 2 := by
  have h : Model.toDyadic? (asLib (0.5 : Float)) = some
      { negative := false, significand := 4503599627370496, exponent := -53 } := by rfl
  refine ⟨by unfold Fin64; rfl, ?_⟩
  unfold dec
  rw [Model.toReal_eq, h]
  norm_num [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand]

theorem diffusivity_ok : Fin64 (0.01 : Float) ∧ dec (0.01 : Float) = storedD :=
  ⟨by unfold Fin64; rfl, Model.fw_toReal_D001⟩

/-- The squared spacing computed by the solver is the stored value used in the RC2 proofs. -/
theorem dxsq_ok : Fin64 (_root_.dx * _root_.dx) ∧ dec (_root_.dx * _root_.dx) = storedQ := by
  have hbits : _root_.dx * _root_.dx = Float.ofBits 4552433058849999762 := by decide +kernel
  rw [hbits]
  have h : Model.toDyadic? (asLib (Float.ofBits 4552433058849999762)) = some
      { negative := false, significand := 8301034833169298, exponent := -65 } := by rfl
  refine ⟨by unfold Fin64; rfl, ?_⟩
  unfold dec
  rw [Model.toReal_eq, h]
  norm_num [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand, storedQ]

/-- A finite double is a fixed point of binary64 rounding. -/
theorem rep (f : Float) (hf : Fin64 f) : Model.roundAt binary64 (dec f) = dec f :=
  Model.roundAt_toReal_eq (asLib f) hf

/-- On the bounded domain, the RC2 arithmetic rounds exactly as binary64 does. -/
theorem round_agrees (x : ℝ) (hx : |x| ≤ 1000000) :
    c1Arithmetic.round x = Model.roundAt binary64 x := by
  have h : c1Arithmetic.round = extendRound 1000000 (Model.roundAt binary64) := rfl
  rw [h]
  exact extendRound_agrees 1000000 (Model.roundAt binary64) x hx

/-- One Euler expression of the solver, decoded, for inputs of magnitude at most 4. -/
theorem euler_ok (l c r dt dx2 : Float)
    (fl : Fin64 l) (fc : Fin64 c) (fr : Fin64 r) (ft : Fin64 dt) (fq : Fin64 dx2)
    (hq : dec dx2 = storedQ)
    (hl : |dec l| ≤ 4) (hc : |dec c| ≤ 4) (hr : |dec r| ≤ 4) (ht : |dec dt| ≤ 9/2000) :
    Fin64 (_root_.euler l c r dt dx2) ∧
      dec (_root_.euler l c r dt dx2) =
        roundedEuler c1Arithmetic (dec l) (dec c) (dec r) (dec dt) storedD storedQ := by
  have hu : c1Arithmetic.unit ≤ 1 := by norm_num [c1Arithmetic, arithmeticFromBoundedLaws]
  have he : c1Arithmetic.allowance ≤ 1 := by norm_num [c1Arithmetic, arithmeticFromBoundedLaws]
  have domain := (storedEuler_operand_domain c1Arithmetic hu he _ _ _ _ hl hc hr ht).1
  unfold EulerOperandDomain at domain
  dsimp only at domain
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := domain
  have ag := round_agrees
  -- 2.0 * c is exact
  have b0 : |dec (2.0 : Float) * dec c| ≤ 1000000 := by
    rw [two_ok.2, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  obtain ⟨f0, d0⟩ := mul_ok 2.0 c two_ok.1 fc b0
  rw [two_ok.2, R, c1_double_grid_exact _ (rep c fc)] at d0
  -- r - 2.0 * c
  obtain ⟨f1, d1⟩ := sub_ok r (2.0 * c) fr f0 (by rw [d0]; exact h1)
  rw [d0, R, ← ag _ h1] at d1
  -- ... + l
  obtain ⟨f2, d2⟩ := add_ok (r - 2.0 * c) l f1 fl (by rw [d1]; exact h2)
  rw [d1, R, ← ag _ h2] at d2
  -- ... / dx2
  obtain ⟨f3, d3⟩ := div_ok (r - 2.0 * c + l) dx2 f2 fq (by rw [hq]; exact storedQ_pos.ne')
    (by rw [d2, hq]; exact h3)
  rw [d2, hq, R, ← ag _ h3] at d3
  -- 0.01 * ...
  obtain ⟨f4, d4⟩ := mul_ok 0.01 ((r - 2.0 * c + l) / dx2) diffusivity_ok.1 f3
    (by rw [diffusivity_ok.2, d3]; exact h4)
  rw [diffusivity_ok.2, d3, R, ← ag _ h4] at d4
  -- dt * ...
  obtain ⟨f5, d5⟩ := mul_ok dt (0.01 * ((r - 2.0 * c + l) / dx2)) ft f4
    (by rw [d4]; exact h5)
  rw [d4, R, ← ag _ h5] at d5
  -- c + ...
  obtain ⟨f6, d6⟩ := add_ok c (dt * (0.01 * ((r - 2.0 * c + l) / dx2))) fc f5
    (by rw [d5]; exact h6)
  rw [d5, R, ← ag _ h6] at d6
  unfold _root_.euler roundedEuler roundedStencil
  exact ⟨f6, d6⟩

/-- Cell `i` of an array, read the way the solver reads it. -/
noncomputable def cells (u : Array Float) (i : Fin 400) : Model binary64 := asLib (u.getD i.val 0)

theorem getD_ofFn {n : Nat} (f : Fin n → Float) (i : Nat) (h : i < n) :
    (Array.ofFn f).getD i 0 = f ⟨i, h⟩ := by
  simp [Array.getD, h]

theorem stage_size (u : Array Float) (dt dx2 : Float) :
    (_root_.stage u dt dx2).size = u.size := by
  simp [_root_.stage]

theorem stage_cell (u : Array Float) (hs : u.size = 400) (dt dx2 : Float) (i : Fin 400) :
    (_root_.stage u dt dx2).getD i.val 0 =
      _root_.euler (u.getD (left i).val 0) (u.getD i.val 0) (u.getD (right i).val 0) dt dx2 := by
  have hr : (right i).val = min (i.val + 1) (u.size - 1) := by
    have := i.isLt
    unfold right
    split_ifs <;> simp_all <;> omega
  unfold _root_.stage
  rw [getD_ofFn _ i.val (by rw [hs]; exact i.isLt), hr]
  rfl

theorem heun_size (dt dx2 : Float) (u : Array Float) :
    (_root_.heun dt dx2 u).size = u.size := by
  simp [_root_.heun]

theorem heun_cell (u : Array Float) (hs : u.size = 400) (dt dx2 : Float) (i : Fin 400) :
    (_root_.heun dt dx2 u).getD i.val 0 =
      0.5 * u.getD i.val 0 +
        0.5 * (_root_.stage (_root_.stage u dt dx2) dt dx2).getD i.val 0 := by
  unfold _root_.heun
  rw [getD_ofFn _ i.val (by rw [hs]; exact i.isLt)]

/-- **One step of the Lean solver equals the interpreted step.** -/
theorem heun_eq_interpretedStep (u : Array Float) (dt : Float) (hs : u.size = 400)
    (hf : ∀ i, Model.isFinite (cells u i) = true)
    (hu : ∀ i, |Model.toReal (cells u i)| ≤ 2)
    (ft : Fin64 dt) (ht : |dec dt| ≤ 9/2000) (i : Fin 400) :
    Model.isFinite (cells (_root_.heun dt (_root_.dx * _root_.dx) u) i) = true ∧
      Model.toReal (cells (_root_.heun dt (_root_.dx * _root_.dx) u) i) =
        FluxWitnessC2.interpretedStep (fun j => Model.toReal (cells u j)) (dec dt) i := by
  obtain ⟨fq, dq⟩ := dxsq_ok
  have hu4 : ∀ j, |Model.toReal (cells u j)| ≤ 4 := fun j => (hu j).trans (by norm_num)
  let s : Fin 400 → ℝ := fun j => roundedEuler c1Arithmetic (Model.toReal (cells u (left j)))
    (Model.toReal (cells u j)) (Model.toReal (cells u (right j))) (dec dt) storedD storedQ
  have st1 (j : Fin 400) :
      Fin64 ((_root_.stage u dt (_root_.dx * _root_.dx)).getD j.val 0) ∧
        dec ((_root_.stage u dt (_root_.dx * _root_.dx)).getD j.val 0) = s j := by
    rw [stage_cell u hs]
    exact euler_ok _ _ _ dt _ (hf _) (hf _) (hf _) ft fq dq (hu4 _) (hu4 _) (hu4 _) ht
  have hs4 (j : Fin 400) : |s j| ≤ 4 := c1_first_stage_bound _ _ _ _ (hu _) (hu _) (hu _) ht
  have hs1 : (_root_.stage u dt (_root_.dx * _root_.dx)).size = 400 :=
    (stage_size _ _ _).trans hs
  let t : ℝ := roundedEuler c1Arithmetic (s (left i)) (s i) (s (right i)) (dec dt) storedD storedQ
  obtain ⟨f2, d2⟩ :
      Fin64 ((_root_.stage (_root_.stage u dt (_root_.dx * _root_.dx)) dt
          (_root_.dx * _root_.dx)).getD i.val 0) ∧
        dec ((_root_.stage (_root_.stage u dt (_root_.dx * _root_.dx)) dt
          (_root_.dx * _root_.dx)).getD i.val 0) = t := by
    rw [stage_cell _ hs1]
    have h := euler_ok _ _ _ dt _ (st1 (left i)).1 (st1 i).1 (st1 (right i)).1 ft fq dq
      (by rw [(st1 _).2]; exact hs4 _) (by rw [(st1 _).2]; exact hs4 _)
      (by rw [(st1 _).2]; exact hs4 _) ht
    rw [(st1 (left i)).2, (st1 i).2, (st1 (right i)).2] at h
    exact h
  have hunit : c1Arithmetic.unit ≤ 1 := by norm_num [c1Arithmetic, arithmeticFromBoundedLaws]
  have hallow : c1Arithmetic.allowance ≤ 1 := by
    norm_num [c1Arithmetic, arithmeticFromBoundedLaws]
  have ht487 : |t| ≤ 487 := (storedEuler_operand_domain c1Arithmetic hunit hallow _ _ _ _
    (hs4 (left i)) (hs4 i) (hs4 (right i)) ht).2
  -- the two halves
  have hui : |dec (u.getD i.val 0)| ≤ 2 := hu i
  have hhalf (x : ℝ) : (1/2 : ℝ) * x = x / 2 := by ring
  have hhalfabs (x : ℝ) : |x / 2| = |x| / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨fa, da⟩ := mul_ok 0.5 (u.getD i.val 0) half_ok.1 (hf i)
    (by rw [half_ok.2, hhalf, hhalfabs]; linarith)
  obtain ⟨fb, db⟩ := mul_ok 0.5 _ half_ok.1 f2
    (by rw [half_ok.2, hhalf, hhalfabs, d2]; linarith)
  rw [half_ok.2, hhalf] at da db
  rw [d2] at db
  have rnd (x B : ℝ) (hx : |x| ≤ B) (hB : B ≤ 1000) : |R x| ≤ B + 1 := by
    have h := heat_rounding_b64.binary64_bounded_round_law x (by linarith)
    have h' := abs_add_le (Model.roundAt binary64 x - x) x
    rw [sub_add_cancel] at h'
    have := abs_nonneg x
    norm_num at h ⊢
    linarith
  have ba := rnd (dec (u.getD i.val 0) / 2) 1 (by rw [hhalfabs]; linarith) (by norm_num)
  have bb := rnd (t / 2) 244 (by rw [hhalfabs]; linarith) (by norm_num)
  obtain ⟨fc, dc⟩ := add_ok _ _ fa fb (by
    rw [da, db]
    exact (abs_add_le _ _).trans (by linarith))
  rw [da, db] at dc
  have hfinal := heun_cell u hs dt (_root_.dx * _root_.dx) i
  refine ⟨by unfold cells; rw [hfinal]; exact fc, ?_⟩
  rw [FluxWitnessC2.decoded_step_agrees (cells u) (dec dt) hf hu ht i]
  have hlhs : Model.toReal (cells (_root_.heun dt (_root_.dx * _root_.dx) u) i) =
      R (R (dec (u.getD i.val 0) / 2) + R (t / 2)) := by
    unfold cells
    rw [hfinal]
    exact dc
  rw [hlhs]
  have htRep : Model.roundAt binary64 t = t := by
    have h := rep _ f2
    rwa [d2] at h
  exact (boundedHalfSum_eq_explicit_rounded (dec (u.getD i.val 0)) t hui ht487
    (rep _ (hf i)) htRep).symm

end FluxWitnessP2


