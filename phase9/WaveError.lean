import StringGrid
import WaveMethod
import WaveSolver
import LineEquation

/-! Total error of the floating-point program for a string with fixed ends. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP9
open Set FluxWitnessP7
open FluxWitnessP2 (dec Fin64 two_ok half_ok getD_ofFn)

/-! ### Rounding, computed by Lean from the program -/

theorem string_rounding {r p u l e : Float} {M : ℝ} (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100)
    (hr : Fin64 r ∧ |dec r| ≤ 1) (hp : Fin64 p ∧ |dec p| ≤ M) (hu : Fin64 u ∧ |dec u| ≤ M)
    (hl : Fin64 l ∧ |dec l| ≤ M) (he : Fin64 e ∧ |dec e| ≤ M) :
    Fin64 (stringCell r p u l e) ∧ |dec (stringCell r p u l e) -
      (2 * dec u - dec p + dec r * ((dec l - dec u) + (dec e - dec u)))| ≤ 25 * (1/2^53 * M) := by
  have h := rounding_bound [⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] [r, p, u, l, e]
    (formula% stringCell) M 1 25 hM0 hM1
    ⟨within_unit rfl hr.1 hr.2, within_cell hp.1 hp.2, within_cell hu.1 hu.2,
      within_cell hl.1 hl.2, within_cell he.1 he.2, trivial⟩
    (by
      simp only [Formula.Literals, and_true]
      exact ⟨two_ok.1, by rw [two_ok.2]; norm_num⟩) (by decide +kernel)
  rw [zpow_one] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [Formula.exact] at h2
  norm_num at h2 ⊢
  exact h2

theorem first_rounding {r w u l e : Float} {M : ℝ} (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100)
    (hr : Fin64 r ∧ |dec r| ≤ 1) (hw : Fin64 w ∧ |dec w| ≤ M) (hu : Fin64 u ∧ |dec u| ≤ M)
    (hl : Fin64 l ∧ |dec l| ≤ M) (he : Fin64 e ∧ |dec e| ≤ M) :
    Fin64 (firstCell r w u l e) ∧ |dec (firstCell r w u l e) -
      (dec u + dec w + 1/2 * (dec r * ((dec l - dec u) + (dec e - dec u))))| ≤ 15 * (1/2^53 * M) := by
  have h := rounding_bound [⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] [r, w, u, l, e]
    (formula% firstCell) M 1 15 hM0 hM1
    ⟨within_unit rfl hr.1 hr.2, within_cell hw.1 hw.2, within_cell hu.1 hu.2,
      within_cell hl.1 hl.2, within_cell he.1 he.2, trivial⟩
    (by
      simp only [Formula.Literals, and_true, true_and]
      exact ⟨half_ok.1, by rw [half_ok.2]; norm_num⟩) (by decide +kernel)
  rw [zpow_one] at h
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  simp only [Formula.exact] at h2
  norm_num at h2 ⊢
  exact h2

/-! ### The arrays of the program -/

theorem inner_size (n : Nat) (f : Nat → Float) : (inner n f).size = n := by simp [inner]

theorem inner_get (n : Nat) (f : Nat → Float) (m : Nat) (hm : m < n) :
    (inner n f).getD m 0 = if m = 0 ∨ m + 1 = n then 0 else f m := by
  unfold inner
  rw [getD_ofFn _ m hm]

theorem string_zero (r : Float) (w u : Array Float) : string r w u 0 = u := rfl
theorem string_one (r : Float) (w u : Array Float) : string r w u 1 = firstStep r w u := rfl
theorem string_next (r : Float) (w u : Array Float) (k : Nat) :
    string r w u (k+2) = nextStep r (string r w u k) (string r w u (k+1)) := rfl

theorem string_size (r : Float) (w u : Array Float) (n : Nat) (hu : u.size = n) :
    ∀ k, (string r w u k).size = n ∧ (string r w u (k+1)).size = n := by
  intro k
  induction k with
  | zero => exact ⟨hu, by rw [string_one, firstStep, inner_size, hu]⟩
  | succ k ih => exact ⟨ih.2, by rw [string_next, nextStep, inner_size, ih.2]⟩

open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.BinaryInterchange.FloatFormat in
theorem zero_ok : Fin64 (0 : Float) ∧ dec (0 : Float) = 0 := by
  have h : Model.toDyadic?
      (FluxWitnessR1.asLib (0 : Float)) = some
        { negative := false, significand := 0, exponent := 0 } := by rfl
  refine ⟨by unfold Fin64; rfl, ?_⟩
  unfold dec
  rw [Model.toReal_eq, h]
  norm_num [FloatLib.Numerics.Dyadic.toReal, FloatLib.Numerics.Dyadic.signedSignificand]

/-! ### The total error -/

/-- Method error of one step, and of the first step. `a` is the stored `(c dt / h)²`. -/
noncomputable def stepDefect (c dt h a F2 F4 G2 G4 : ℝ) : ℝ :=
  |(c*dt)^2 - a * h^2| * (F2 + G2) + ((c*dt)^4 + a * h^4) * (F4 + G4)/12

noncomputable def startDefect (c dt h a F2 F4 G3 G4 : ℝ) : ℝ :=
  |(c*dt)^2 - a * h^2| * F2/2 + (c*dt)^3 * G3/6 + ((c*dt)^4 + a * h^4) * (F4 + G4)/24

set_option maxHeartbeats 2000000 in
/-- **Total error for the vibrating string.**

`U` is any solution of `u_tt = c² u_xx` with starting shape `f` and velocity `g`, both odd about the two ends
`0` and `L`, so that the ends stay fixed. The program runs on `N + 1` points with the stored number `r` for
`(c dt / h)²`, which may be any number from 0 to 1. After `k ≤ K` steps every value is finite and within
`E + 25 K (K+1) (A + E) / 2⁵³` of `U`, where `E` contains the starting errors and the method error. -/
theorem wave_error (N : ℕ) (hN : 2 ≤ N) (L c dt : ℝ) (hL : 0 < L) (hdt : 0 ≤ dt) (f g : ℝ → ℝ)
    (F2 F4 G2 G3 G4 : ℝ) (data : Data c f g F2 F4 G2 G3 G4) (f0 : OddAbout f 0) (fL : OddAbout f L)
    (g0 : OddAbout g 0) (gL : OddAbout g L) (U : ℝ → ℝ → ℝ) (hU : WaveSolution c f g U)
    (r : Float) (w u : Array Float) (hr : Fin64 r) (r0 : 0 ≤ dec r) (r1 : dec r ≤ 1)
    (hu : u.size = N + 1) (K : ℕ) (hK : K ≤ 2^24) (ε0 ω A E : ℝ) (hω : 0 ≤ ω)
    (fin : ∀ m, m ≤ N → Fin64 (u.getD m 0))
    (start : ∀ m : ℕ, m ≤ N → |dec (u.getD m 0) - f (m * (L/N))| ≤ ε0)
    (end0 : dec (u.getD 0 0) = 0) (endN : dec (u.getD N 0) = 0)
    (wfin : ∀ m, 0 < m → m < N → Fin64 (w.getD m 0) ∧ |dec (w.getD m 0)| ≤ A)
    (wstart : ∀ m : ℕ, 0 < m → m < N → |dec (w.getD m 0) - dt * g (m * (L/N))| ≤ ω)
    (size : ∀ k, k ≤ K → ∀ m : ℕ, m ≤ N → |U (m * (L/N)) (k * dt)| ≤ A)
    (hA : 1/2^100 ≤ A) (hAE : A + E ≤ 2^99)
    (hE : ε0 + K * (2 * ε0 + ω + startDefect c dt (L/N) (dec r) F2 F4 G3 G4) +
      K * (K - 1) / 2 * stepDefect c dt (L/N) (dec r) F2 F4 G2 G4 ≤ E) :
    ∀ k, k ≤ K → (string r w u k).size = N + 1 ∧ ∀ m : ℕ, m ≤ N →
      Fin64 ((string r w u k).getD m 0) ∧
        |dec ((string r w u k).getD m 0) - U (m * (L/N)) (k * dt)| ≤
          E + 25 * K * (K+1) * (A + E) / 2^53 := by
  obtain ⟨h, hh⟩ : ∃ h, h = L/N := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = dec r := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = stepDefect c dt h a F2 F4 G2 G4 := ⟨_, rfl⟩
  obtain ⟨τ1, hτ1⟩ : ∃ τ1, τ1 = startDefect c dt h a F2 F4 G3 G4 := ⟨_, rfl⟩
  rw [← hh, ← ha, ← hτ, ← hτ1] at hE
  rw [← ha] at r0 r1
  simp only [← hh] at start wstart size ⊢
  have N0 : (0:ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have h0 : 0 ≤ h := by rw [hh]; positivity
  have hNL : (N:ℝ) * h = L := by
    rw [hh]
    field_simp
  have ε00 : 0 ≤ ε0 := (abs_nonneg _).trans (start 0 (by omega))
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have c0 := data.speed
  have F20 := (abs_nonneg _).trans (data.f2 0)
  have F40 := (abs_nonneg _).trans (data.f4 0)
  have G20 := (abs_nonneg _).trans (ratio_bound c0 (data.g1 0))
  have G30 := (abs_nonneg _).trans (ratio_bound c0 (data.g2 0))
  have G40 := (abs_nonneg _).trans (ratio_bound c0 (data.g3 0))
  have τ0 : 0 ≤ τ := by
    rw [hτ]
    unfold stepDefect
    positivity
  have τ10 : 0 ≤ τ1 := by
    rw [hτ1]
    unfold startDefect
    positivity
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  -- the method error does not decrease with the number of steps
  have grow (k : ℕ) (hk : k + 1 ≤ K) :
      ((k:ℝ)+1) * (ε0 + ω + τ1) + k * ε0 + k * (k+1) / 2 * τ ≤ E := by
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have k1 : (k:ℝ) + 1 ≤ K := by exact_mod_cast hk
    have b1 := mul_le_mul_of_nonneg_right k1 (by linarith : 0 ≤ ε0 + ω + τ1)
    have b2 := mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ K) ε00
    have b3 : (k:ℝ) * (k+1) ≤ K * (K-1) := by nlinarith
    have b4 := mul_le_mul_of_nonneg_right b3 τ0
    linarith
  have E0 : ε0 ≤ E := by
    rcases Nat.eq_zero_or_pos K with hz | hz
    · subst hz
      simpa using hE
    · have k1 : (1:ℝ) ≤ K := by exact_mod_cast hz
      have : 0 ≤ (K:ℝ) * (K-1) / 2 * τ := by
        have : 0 ≤ (K:ℝ) - 1 := by linarith
        positivity
      have : 0 ≤ (K:ℝ) * (2 * ε0 + ω + τ1) := by positivity
      linarith
  obtain ⟨R, hR⟩ : ∃ R, R = 25 * K * (K+1) * (A + E) / 2^53 := ⟨_, rfl⟩
  rw [← hR]
  have AE : 0 < A + E := by linarith
  have R0 : 0 ≤ R := by rw [hR]; positivity
  have R1 : R ≤ A + E := by
    have k1 : (K:ℝ) ≤ 2^24 := by exact_mod_cast hK
    have k2 : 25 * (K:ℝ) * (K+1) ≤ 2^53 := by nlinarith
    rw [hR, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (A + E) := ⟨_, rfl⟩
  have M0 : 1/2^100 ≤ M := by linarith
  have M1 : M ≤ 2^100 := by
    rw [hM]
    calc 2 * (A + E) ≤ 2 * 2^99 := by linarith
      _ = 2^100 := by norm_num
  have M00 : 0 ≤ M := by linarith
  have rok : Fin64 r ∧ |dec r| ≤ 1 := ⟨hr, by rw [← ha, abs_of_nonneg r0]; exact r1⟩
  have sizes := string_size r w u (N+1) hu
  -- program, exact solution, and the difference
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℕ → ℝ, P = fun k m => dec ((string r w u k).getD m 0) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ → ℝ, W = fun k m : ℕ => U (m * h) (k * dt) := ⟨_, rfl⟩
  have P' (k m : ℕ) : dec ((string r w u k).getD m 0) = P k m := by rw [hP]
  have W' (k m : ℕ) : U (m * h) (k * dt) = W k m := by rw [hW]
  have goodSize (k : ℕ) (hk : k ≤ K) (m : ℕ) (hm : m ≤ N) (b : |P k m - W k m| ≤ E + R) :
      |P k m| ≤ M := by
    have h1 := size k hk m hm
    rw [W'] at h1
    have h2 := abs_sub_abs_le_abs_sub (P k m) (W k m)
    linarith
  have endsW (k : ℕ) : W k 0 = 0 ∧ W k N = 0 := by
    have f2 := data.shape.of_le (show (2:WithTop ℕ∞) ≤ 4 by norm_num)
    have g1 := data.push.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)
    rw [hW]
    dsimp only
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, zero_mul]
      exact fixed_end c c0 f g f2 g1 U hU 0 f0 g0 _
    · rw [hNL]
      exact fixed_end c c0 f g f2 g1 U hU L fL gL _
  have endsP (k : ℕ) : (Fin64 ((string r w u k).getD 0 0) ∧ P k 0 = 0) ∧
      Fin64 ((string r w u k).getD N 0) ∧ P k N = 0 := by
    rw [← P', ← P']
    rcases k with _ | _ | k
    · exact ⟨⟨fin 0 (by omega), end0⟩, fin N le_rfl, endN⟩
    · rw [string_one, firstStep, hu, inner_get _ _ _ (by omega), inner_get _ _ _ (by omega)]
      simp only [true_or, or_true, ite_true]
      exact ⟨zero_ok, zero_ok⟩
    · rw [string_next, nextStep, (sizes k).2, inner_get _ _ _ (by omega), inner_get _ _ _ (by omega)]
      simp only [true_or, or_true, ite_true]
      exact ⟨zero_ok, zero_ok⟩
  have place (m : ℕ) (hm : 0 < m) : ((m-1 : ℕ):ℝ) * h = m * h - h ∧ ((m+1 : ℕ):ℝ) * h = m * h + h := by
    have : ((m-1 : ℕ):ℝ) = m - 1 := by
      rw [Nat.cast_sub hm]
      norm_num
    constructor
    · rw [this]
      ring
    · push_cast
      ring
  -- one step of the program
  have cell (j : ℕ) (hj : j + 1 ≤ K)
      (g0 : ∀ m, m ≤ N → Fin64 ((string r w u j).getD m 0) ∧ |P j m - W j m| ≤ E + R)
      (g1 : ∀ m, m ≤ N → Fin64 ((string r w u (j+1)).getD m 0) ∧ |P (j+1) m - W (j+1) m| ≤ E + R)
      (m : ℕ) (m0 : 0 < m) (m1 : m < N) : Fin64 ((string r w u (j+2)).getD m 0) ∧
        |P (j+2) m - (2 * (1 - a) * P (j+1) m + a * (P (j+1) (m+1) + P (j+1) (m-1)) - P j m)| ≤
          25 * (1/2^53 * M) := by
    have b0 (i : ℕ) (hi : i ≤ N) : Fin64 ((string r w u j).getD i 0) ∧
        |dec ((string r w u j).getD i 0)| ≤ M :=
      ⟨(g0 i hi).1, by rw [P']; exact goodSize j (by omega) i hi (g0 i hi).2⟩
    have b1 (i : ℕ) (hi : i ≤ N) : Fin64 ((string r w u (j+1)).getD i 0) ∧
        |dec ((string r w u (j+1)).getD i 0)| ≤ M :=
      ⟨(g1 i hi).1, by rw [P']; exact goodSize (j+1) hj i hi (g1 i hi).2⟩
    have q := string_rounding M0 M1 rok (b0 m (by omega)) (b1 m (by omega)) (b1 (m-1) (by omega))
      (b1 (m+1) (by omega))
    have e : (string r w u (j+2)).getD m 0 = stringCell r ((string r w u j).getD m 0)
        ((string r w u (j+1)).getD m 0) ((string r w u (j+1)).getD (m-1) 0)
          ((string r w u (j+1)).getD (m+1) 0) := by
      rw [string_next, nextStep, (sizes j).2, inner_get _ _ _ (by omega), ite_eq_right (by omega)]
    rw [← e, P', P', P', P', P', ← ha] at q
    refine ⟨q.1, ?_⟩
    rw [show 2 * (1 - a) * P (j+1) m + a * (P (j+1) (m+1) + P (j+1) (m-1)) - P j m =
      2 * P (j+1) m - P j m + a * ((P (j+1) (m-1) - P (j+1) m) + (P (j+1) (m+1) - P (j+1) m)) by ring]
    exact q.2
  -- one step of the exact solution
  have defect (j m : ℕ) (m0 : 0 < m) : |W (j+2) m -
      (2 * (1 - a) * W (j+1) m + a * (W (j+1) (m+1) + W (j+1) (m-1)) - W j m)| ≤ τ := by
    have q := step_defect data U hU (m * h) (((j+1 : ℕ):ℝ) * dt) dt h a hdt h0 r0
    rw [hW, hτ]
    dsimp only
    rw [(place m m0).1, (place m m0).2, show ((j+2 : ℕ):ℝ) * dt = ((j+1 : ℕ):ℝ) * dt + dt by push_cast; ring]
    have e : (j:ℝ) * dt = ((j+1 : ℕ):ℝ) * dt - dt := by push_cast; ring
    rw [e]
    exact q
  -- the first step
  have one (hk : 1 ≤ K) (m : ℕ) (hm : m ≤ N) : Fin64 ((string r w u 1).getD m 0) ∧
      |P 1 m - W 1 m| ≤ ε0 + ω + τ1 + 15 * (1/2^53 * M) := by
    have pos : 0 ≤ ε0 + ω + τ1 + 15 * (1/2^53 * M) := by positivity
    by_cases i0 : m = 0
    · subst i0
      refine ⟨(endsP 1).1.1, ?_⟩
      rw [(endsP 1).1.2, (endsW 1).1, sub_self, abs_zero]
      exact pos
    by_cases iN : m = N
    · subst iN
      refine ⟨(endsP 1).2.1, ?_⟩
      rw [(endsP 1).2.2, (endsW 1).2, sub_self, abs_zero]
      exact pos
    have m0 : 0 < m := by omega
    have b (i : ℕ) (hi : i ≤ N) : Fin64 (u.getD i 0) ∧ |dec (u.getD i 0)| ≤ M := by
      refine ⟨fin i hi, ?_⟩
      have h1 := size 0 (by omega) i hi
      rw [Nat.cast_zero, zero_mul, hU.start] at h1
      have h2 := abs_sub_abs_le_abs_sub (dec (u.getD i 0)) (f (i * h))
      have h3 := start i hi
      linarith
    have q := first_rounding M0 M1 rok ⟨(wfin m m0 (by omega)).1, by
      have := (wfin m m0 (by omega)).2
      linarith⟩ (b m (by omega)) (b (m-1) (by omega)) (b (m+1) (by omega))
    have e : (string r w u 1).getD m 0 = firstCell r (w.getD m 0) (u.getD m 0) (u.getD (m-1) 0)
        (u.getD (m+1) 0) := by
      rw [string_one, firstStep, hu, inner_get _ _ _ (by omega), ite_eq_right (by omega)]
    rw [← e, P', ← ha] at q
    refine ⟨q.1, ?_⟩
    have t := first_defect data U hU (m * h) dt h a hdt h0 r0
    have eW : W 1 m = U (m * h) dt := by
      rw [hW]
      simp
    have et : τ1 = |(c*dt)^2 - a * h^2| * F2/2 + (c*dt)^3 * G3/6 +
        ((c*dt)^4 + a * h^4) * (F4 + G4)/24 := by
      rw [hτ1]
      rfl
    rw [← eW, ← et] at t
    have s2 := abs_le.mp (start (m-1) (by omega))
    have s3 := abs_le.mp (start (m+1) (by omega))
    rw [(place m m0).1] at s2
    rw [(place m m0).2] at s3
    have ra : 0 ≤ 1 - a := by linarith
    have key : P 1 m - W 1 m =
        (P 1 m - (dec (u.getD m 0) + dec (w.getD m 0) + 1/2 * (a * ((dec (u.getD (m-1) 0) -
          dec (u.getD m 0)) + (dec (u.getD (m+1) 0) - dec (u.getD m 0)))))) +
        (1 - a) * (dec (u.getD m 0) - f (m * h)) +
        a * ((dec (u.getD (m-1) 0) - f (m * h - h)) + (dec (u.getD (m+1) 0) - f (m * h + h))) / 2 +
        (dec (w.getD m 0) - dt * g (m * h)) -
        (W 1 m - ((1 - a) * f (m * h) + dt * g (m * h) +
          a/2 * (f (m * h + h) + f (m * h - h)))) := by ring
    have v1 : |(1 - a) * (dec (u.getD m 0) - f (m * h))| ≤ (1 - a) * ε0 := by
      rw [abs_mul, abs_of_nonneg ra]
      exact mul_le_mul_of_nonneg_left (start m hm) ra
    have v2 : |a * ((dec (u.getD (m-1) 0) - f (m * h - h)) +
        (dec (u.getD (m+1) 0) - f (m * h + h))) / 2| ≤ a * ε0 := by
      have b := (abs_le.mpr ⟨by linarith [s2.1, s3.1], by linarith [s2.2, s3.2]⟩ :
        |(dec (u.getD (m-1) 0) - f (m * h - h)) + (dec (u.getD (m+1) 0) - f (m * h + h))| ≤ 2 * ε0)
      rw [abs_div, abs_mul, abs_of_nonneg r0, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      have := mul_le_mul_of_nonneg_left b r0
      linarith
    rw [key]
    have z1 := abs_le.mp q.2
    have z2 := abs_le.mp v1
    have z3 := abs_le.mp v2
    have z4 := abs_le.mp (wstart m m0 (by omega))
    have z5 := abs_le.mp t
    generalize P 1 m - (dec (u.getD m 0) + dec (w.getD m 0) + 1/2 * (a * ((dec (u.getD (m-1) 0) -
          dec (u.getD m 0)) + (dec (u.getD (m+1) 0) - dec (u.getD m 0))))) = x1 at z1 ⊢
    generalize (1 - a) * (dec (u.getD m 0) - f (m * h)) = x2 at z2 ⊢
    generalize a * ((dec (u.getD (m-1) 0) - f (m * h - h)) +
        (dec (u.getD (m+1) 0) - f (m * h + h))) / 2 = x3 at z3 ⊢
    generalize dec (w.getD m 0) - dt * g (m * h) = x4 at z4 ⊢
    generalize W 1 m - ((1 - a) * f (m * h) + dt * g (m * h) +
          a/2 * (f (m * h + h) + f (m * h - h))) = x5 at z5 ⊢
    obtain ⟨z1a, z1b⟩ := z1
    obtain ⟨z2a, z2b⟩ := z2
    obtain ⟨z3a, z3b⟩ := z3
    obtain ⟨z4a, z4b⟩ := z4
    obtain ⟨z5a, z5b⟩ := z5
    rw [abs_le]
    constructor <;> linarith only [z1a, z1b, z2a, z2b, z3a, z3b, z4a, z4b, z5a, z5b]
  -- all steps
  have all : ∀ k, k ≤ K → ∀ m, m ≤ N →
      Fin64 ((string r w u k).getD m 0) ∧ |P k m - W k m| ≤ E + R := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk m hm
      rcases k with _ | _ | k
      · refine ⟨fin m hm, ?_⟩
        have e1 : P 0 m = dec (u.getD m 0) := by
          rw [← P']
          rfl
        have e2 : W 0 m = f (m * h) := by
          rw [← W', Nat.cast_zero, zero_mul, hU.start]
        rw [e1, e2]
        linarith [start m hm]
      · have q := one hk m hm
        refine ⟨q.1, q.2.trans ?_⟩
        have g := grow 0 (by omega)
        have k1 : (1:ℝ) ≤ K := by exact_mod_cast hk
        have : 15 * (1/2^53 * M) ≤ R := by
          rw [hR, hM]
          have : 15 * (1/2^53 * (2 * (A + E))) = 30 * (A + E) / 2^53 := by ring
          rw [this]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ AE.le
          nlinarith
        simp only [Nat.cast_zero] at g
        linarith
      · have st := string_stable N hN a r0 r1 (fun k m => P k m - W k m)
          (fun j m => (P (j+2) m - W (j+2) m) - (2 * (1 - a) * (P (j+1) m - W (j+1) m) +
            a * ((P (j+1) (m+1) - W (j+1) (m+1)) + (P (j+1) (m-1) - W (j+1) (m-1))) -
              (P j m - W j m))) ε0 (ε0 + ω + τ1 + 15 * (1/2^53 * M)) (τ + 25 * (1/2^53 * M)) (k+1)
          (by positivity) (fun j _ => by rw [(endsP j).1.2, (endsW j).1, sub_self])
          (fun j _ => by rw [(endsP j).2.2, (endsW j).2, sub_self])
          (fun j _ i _ _ => by ring) (fun i hi => by
            have e1 : P 0 i = dec (u.getD i 0) := by
              rw [← P']
              rfl
            have e2 : W 0 i = f (i * h) := by
              rw [← W', Nat.cast_zero, zero_mul, hU.start]
            rw [e1, e2]
            exact start i hi)
          (fun i hi => (one (by omega) i hi).2)
          (fun j hj i i0 i1 => by
            have q := (cell j (by omega) (ih j (by omega) (by omega)) (ih (j+1) (by omega) (by omega))
              i i0 i1).2
            have t := defect j i i0
            have q := abs_le.mp q
            have t := abs_le.mp t
            rw [abs_le]
            constructor <;> linarith [q.1, q.2, t.1, t.2]) m hm
        have finite : Fin64 ((string r w u (k+2)).getD m 0) := by
          by_cases i0 : m = 0
          · subst i0
            exact (endsP _).1.1
          by_cases iN : m = N
          · subst iN
            exact (endsP _).2.1
          exact (cell k (by omega) (ih k (by omega) (by omega)) (ih (k+1) (by omega) (by omega)) m
            (by omega) (by omega)).1
        refine ⟨finite, st.trans ?_⟩
        have g := grow (k+1) (by omega)
        have k1 : ((k+1 : ℕ):ℝ) + 1 ≤ K := by exact_mod_cast hk
        have kp : (0:ℝ) ≤ ((k+1 : ℕ):ℝ) := Nat.cast_nonneg _
        obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((k+1 : ℕ):ℝ) := ⟨_, rfl⟩
        rw [← hκ] at g k1 kp ⊢
        have small : (15 * (κ + 1) + 25 * (κ * (κ + 1) / 2)) * (1/2^53 * M) ≤ R := by
          have : (15 * (κ + 1) + 25 * (κ * (κ + 1) / 2)) * (1/2^53 * M) =
              (30 * (κ+1) + 25 * κ * (κ+1)) * (A + E) / 2^53 := by
            rw [hM]
            ring
          rw [this, hR]
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ AE.le
          nlinarith
        linarith
  intro k hk
  refine ⟨(sizes k).1, fun m hm => ?_⟩
  rw [P', W']
  exact all k hk m hm

end FluxWitnessP9
