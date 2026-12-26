import ReadFormula
import NearCore
import Taylor
import EquationSolvers

/-! Total error for `u_t = D u_xx - a u_x - κ u + F` in one dimension.

Diffusivity, speed, cooling and source may depend on place and time. Cooling, transport with
diffusion, and variable coefficients are all cases of this one theorem. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP7
open Set heat_grid_bridge FluxWitnessP3 FluxWitnessP6
open FluxWitnessP2 (dec Fin64)

theorem within_unit {x M : ℝ} {c : Float} (_ : x = dec c) (f : Fin64 c) (h : |dec c| ≤ 1) :
    Within ⟨1, 0, 0⟩ M c := ⟨f, by simpa using h, by simp⟩

theorem within_cell {M : ℝ} {c : Float} (f : Fin64 c) (h : |dec c| ≤ M) :
    Within ⟨1, 1, 0⟩ M c := ⟨f, by simpa using h, by simp⟩

theorem steps_eq (P : Nat → Array Float → Array Float) (u : Array Float) (k : Nat) :
    steps P k u = iter P k u := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [steps, iter, ih]

/-- **Rounding of one cell. The number 32 is computed by Lean from the program.** -/
theorem line_rounding {p m g s u l r : Float} {M : ℝ} (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100)
    (hp : Fin64 p ∧ |dec p| ≤ 1) (hm : Fin64 m ∧ |dec m| ≤ 1) (hg : Fin64 g ∧ |dec g| ≤ 1)
    (hs : Fin64 s ∧ |dec s| ≤ M) (hu : Fin64 u ∧ |dec u| ≤ M) (hl : Fin64 l ∧ |dec l| ≤ M)
    (hr : Fin64 r ∧ |dec r| ≤ M) :
    Fin64 (lineCell p m g s u l r) ∧
      |dec (lineCell p m g s u l r) - (dec u + (dec p * (dec r - dec u) - dec m * (dec u - dec l)) -
        dec g * dec u + dec s)| ≤ 32 * (1/2^53 * M) := by
  have h := rounding_bound
    [⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,0,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] [p, m, g, s, u, l, r]
    (formula% lineCell) M 1 32 hM0 hM1
    ⟨within_unit rfl hp.1 hp.2, within_unit rfl hm.1 hm.2, within_unit rfl hg.1 hg.2,
      within_cell hs.1 hs.2, within_cell hu.1 hu.2, within_cell hl.1 hl.2, within_cell hr.1 hr.2,
      trivial⟩ (by simp [Formula.Literals]) (by decide +kernel)
  rw [zpow_one] at h
  exact_mod_cast h

/-- The step in exact arithmetic, with weights `p`, `m`, `g` and source `s`. -/
noncomputable def lineExact {n : Nat} (p m g s v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i + (p i * (v (next i) - v i) - m i * (v i - v (prev i))) - g i * v i + s i

theorem line_stable {n : Nat} (p m g s v v' : Fin n → ℝ) (e : ℝ) (he : ∀ i, |v i - v' i| ≤ e)
    (i : Fin n) (hp : 0 ≤ p i) (hm : 0 ≤ m i) (hg : 0 ≤ g i) (h1 : p i + m i + g i ≤ 1) :
    |lineExact p m g s v i - lineExact p m g s v' i| ≤ 1 * e := by
  have e0 : 0 ≤ e := (abs_nonneg _).trans (he i)
  unfold lineExact
  rw [show v i + (p i * (v (next i) - v i) - m i * (v i - v (prev i))) - g i * v i + s i -
      (v' i + (p i * (v' (next i) - v' i) - m i * (v' i - v' (prev i))) - g i * v' i + s i) =
    (1 - p i - m i - g i) * (v i - v' i) + p i * (v (next i) - v' (next i)) +
      m i * (v (prev i) - v' (prev i)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg hm,
    abs_of_nonneg (by linarith : 0 ≤ 1 - p i - m i - g i)]
  have a := mul_le_mul_of_nonneg_left (he i) (by linarith : 0 ≤ 1 - p i - m i - g i)
  have b := mul_le_mul_of_nonneg_left (he (next i)) hp
  have c := mul_le_mul_of_nonneg_left (he (prev i)) hm
  nlinarith

/-- A smooth periodic solution on `[0, T]`, with bounds for its size and derivatives.
The speed is `ap - am` with `ap, am ≥ 0`, so it may have either sign. -/
structure LineSolution (L T : ℝ) (D ap am κ F U Ut Utt U1 U2 U3 U4 : ℝ → ℝ → ℝ)
    (A B2 B4 Btt : ℝ) : Prop where
  per : ∀ t x, U (x + L) t = U x t
  dt : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => U x s) (Ut x t) t
  dtt : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => Ut x s) (Utt x t) t
  d1 : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y => U y t) (U1 x t) x
  d2 : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y => U1 y t) (U2 x t) x
  d3 : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y => U2 y t) (U3 x t) x
  d4 : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y => U3 y t) (U4 x t) x
  size : ∀ x, ∀ t ∈ Icc 0 T, |U x t| ≤ A
  b2 : ∀ x, ∀ t ∈ Icc 0 T, |U2 x t| ≤ B2
  b4 : ∀ x, ∀ t ∈ Icc 0 T, |U4 x t| ≤ B4
  btt : ∀ x, ∀ t ∈ Icc 0 T, |Utt x t| ≤ Btt
  eq : ∀ x, ∀ t ∈ Icc 0 T,
    Ut x t = D x t * U2 x t - (ap x t - am x t) * U1 x t - κ x t * U x t + F x t

/-- One step with the ideal weights misses the solution by the usual truncation error. -/
theorem line_truncation (U0 Ur Ul Un Ux Uxx Ut D ap am κ f τ h B2 B4 Btt D0 a0 : ℝ) (hh : 0 < h)
    (hτ : 0 ≤ τ) (hD : 0 ≤ D) (hD0 : D ≤ D0) (hap : 0 ≤ ap) (ham : 0 ≤ am) (ha0 : ap + am ≤ a0)
    (B20 : 0 ≤ B2) (B40 : 0 ≤ B4) (hs : |Ur + Ul - 2 * U0 - h^2 * Uxx| ≤ B4 * h^4/12)
    (hr : |Ur - U0 - h * Ux| ≤ B2 * h^2/2) (hl : |Ul - U0 + h * Ux| ≤ B2 * h^2/2)
    (ht : |Un - U0 - τ * Ut| ≤ Btt * τ^2/2) (eq : Ut = D * Uxx - (ap - am) * Ux - κ * U0 + f) :
    |U0 + (τ * (D/h^2 + am/h) * (Ur - U0) - τ * (D/h^2 + ap/h) * (U0 - Ul)) - τ * κ * U0 + τ * f -
      Un| ≤ τ^2 * Btt/2 + τ * (D0 * h^2 * B4/12 + a0 * h * B2/2) := by
  have split : U0 + (τ * (D/h^2 + am/h) * (Ur - U0) - τ * (D/h^2 + ap/h) * (U0 - Ul)) -
      τ * κ * U0 + τ * f - Un = τ * D/h^2 * (Ur + Ul - 2 * U0 - h^2 * Uxx) +
        τ * am/h * (Ur - U0 - h * Ux) + τ * ap/h * (Ul - U0 + h * Ux) - (Un - U0 - τ * Ut) := by
    rw [eq]
    field_simp
    ring
  rw [split]
  have c0 : 0 ≤ τ * D/h^2 := by positivity
  have c1 : 0 ≤ τ * am/h := by positivity
  have c2 : 0 ≤ τ * ap/h := by positivity
  refine (abs_sub _ _).trans ((add_le_add_left ((abs_add_le _ _).trans
    (add_le_add_left (abs_add_le _ _) _)) _).trans ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg c1, abs_of_nonneg c2]
  have t0 := mul_le_mul_of_nonneg_left hs c0
  have t1 := mul_le_mul_of_nonneg_left hr c1
  have t2 := mul_le_mul_of_nonneg_left hl c2
  have e0 : τ * D/h^2 * (B4 * h^4/12) = D * (τ * (h^2 * B4/12)) := by field_simp
  have e1 : τ * am/h * (B2 * h^2/2) + τ * ap/h * (B2 * h^2/2) =
      (ap + am) * (τ * (h * B2/2)) := by
    field_simp
    ring
  have m0 := mul_le_mul_of_nonneg_right hD0 (by positivity : 0 ≤ τ * (h^2 * B4/12))
  have m1 := mul_le_mul_of_nonneg_right ha0 (by positivity : 0 ≤ τ * (h * B2/2))
  nlinarith

/-- What the stored weights of a step must satisfy at cell `i`: finite, stable, and within `ω` of the
ideal weights for the step `τ`. -/
structure GoodWeights (w : Weights) (i : Nat) (h τ A ω D ap am κ f : ℝ) : Prop where
  fp : Fin64 (w.p.getD i 0)
  fm : Fin64 (w.m.getD i 0)
  fg : Fin64 (w.g.getD i 0)
  fs : Fin64 (w.s.getD i 0)
  p0 : 0 ≤ dec (w.p.getD i 0)
  m0 : 0 ≤ dec (w.m.getD i 0)
  g0 : 0 ≤ dec (w.g.getD i 0)
  stable : dec (w.p.getD i 0) + dec (w.m.getD i 0) + dec (w.g.getD i 0) ≤ 1
  source : |dec (w.s.getD i 0)| ≤ A
  gp : |dec (w.p.getD i 0) - τ * (D/h^2 + am/h)| ≤ ω
  gm : |dec (w.m.getD i 0) - τ * (D/h^2 + ap/h)| ≤ ω
  gg : |dec (w.g.getD i 0) - τ * κ| ≤ ω
  gs : |dec (w.s.getD i 0) - τ * f| ≤ ω * A

/-- Time after `k` steps. -/
noncomputable def clock (τ : Nat → ℝ) (k : Nat) : ℝ := ∑ j ∈ Finset.range k, τ j

/-- Method error of one step: time, space, and stored weights. -/
noncomputable def lineDefect (τ h D0 a0 A B2 B4 Btt ω : ℝ) : ℝ :=
  τ^2 * Btt/2 + τ * (D0 * h^2 * B4/12 + a0 * h * B2/2) + 6 * ω * A

set_option maxHeartbeats 800000 in
/-- **Total error for `u_t = D u_xx - a u_x - κ u + F`, with coefficients depending on place and time.**

`E` is the starting error plus the method error of all steps. The rest is rounding. -/
theorem line_error {n : Nat} (hn : 0 < n) (K : Nat) (hK : (K:ℝ) ≤ 10^13) (L T : ℝ) (hL : 0 < L)
    (D ap am κ F U Ut Utt U1 U2 U3 U4 : ℝ → ℝ → ℝ) (A B2 B4 Btt D0 a0 ω eps0 : ℝ)
    (sol : LineSolution L T D ap am κ F U Ut Utt U1 U2 U3 U4 A B2 B4 Btt)
    (hD : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ D x t ∧ D x t ≤ D0)
    (ha : ∀ x, ∀ t ∈ Icc 0 T, 0 ≤ ap x t ∧ 0 ≤ am x t ∧ ap x t + am x t ≤ a0)
    (τ : Nat → ℝ) (hτ : ∀ k, 0 ≤ τ k) (hT : clock τ K ≤ T) (hω : 0 ≤ ω) (he0 : 0 ≤ eps0)
    (W : Nat → Weights) (hW : ∀ k, k < K → ∀ i : Fin n, GoodWeights (W k) i.val (L/n) (τ k) A ω
      (D (cell (L/n) i) (clock τ k)) (ap (cell (L/n) i) (clock τ k))
      (am (cell (L/n) i) (clock τ k)) (κ (cell (L/n) i) (clock τ k)) (F (cell (L/n) i) (clock τ k)))
    (u : Array Float) (hs : u.size = n) (hfin : AllFinite n u)
    (hinit : ∀ i : Fin n, |val u i - U (cell (L/n) i) 0| ≤ eps0) (E : ℝ)
    (hE : E = eps0 + ∑ k ∈ Finset.range K, lineDefect (τ k) (L/n) D0 a0 A B2 B4 Btt ω)
    (hA0 : 1/2^100 ≤ A) (hA1 : A + E ≤ 2^99) :
    (steps (fun k => lineStep (W k)) K u).size = n ∧
      AllFinite n (steps (fun k => lineStep (W k)) K u) ∧ ∀ i : Fin n,
        |val (steps (fun k => lineStep (W k)) K u) i - U (cell (L/n) i) (clock τ K)| ≤
          E + 64 * K * (A + E) / 2^53 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA0
  have mono {j k : Nat} (h : j ≤ k) : clock τ j ≤ clock τ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => hτ j
  have c0 (k : Nat) : 0 ≤ clock τ k := Finset.sum_nonneg fun j _ => hτ j
  have time (k : Nat) (hk : k ≤ K) : clock τ k ∈ Icc 0 T := ⟨c0 k, (mono hk).trans hT⟩
  have B20 : 0 ≤ B2 := (abs_nonneg _).trans (sol.b2 0 _ (time 0 (Nat.zero_le _)))
  have B40 : 0 ≤ B4 := (abs_nonneg _).trans (sol.b4 0 _ (time 0 (Nat.zero_le _)))
  have Bt0 : 0 ≤ Btt := (abs_nonneg _).trans (sol.btt 0 _ (time 0 (Nat.zero_le _)))
  have D00 : 0 ≤ D0 := (hD 0 _ (time 0 (Nat.zero_le _))).1.trans (hD 0 _ (time 0 (Nat.zero_le _))).2
  have a00 : 0 ≤ a0 := by
    obtain ⟨h1, h2, h3⟩ := ha 0 _ (time 0 (Nat.zero_le _))
    linarith
  have δ0 (k : Nat) : 0 ≤ lineDefect (τ k) (L/n) D0 a0 A B2 B4 Btt ω := by
    have := hτ k
    unfold lineDefect
    positivity
  have E0 : 0 ≤ E := by
    rw [hE]
    exact add_nonneg he0 (Finset.sum_nonneg fun j _ => δ0 j)
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (A + E) := ⟨_, rfl⟩
  have M0 : 1/2^100 ≤ M := by linarith
  have M1 : M ≤ 2^100 := by
    have : (2:ℝ) * 2^99 = 2^100 := by norm_num
    linarith
  have AM : A ≤ M := by linarith
  have total : K * (32 * (1/2^53 * M)) = 64 * K * (A + E) / 2^53 := by
    rw [hM]
    ring
  have fits : 64 * K * (A + E) / 2^53 ≤ A + E := by
    rw [div_le_iff₀ (by positivity)]
    have : (64:ℝ) * 10^13 ≤ 2^53 := by norm_num
    have h1 : 64 * (K:ℝ) ≤ 2^53 := by linarith
    nlinarith
  have main := total_error (n := n) (fun k => lineStep (W k))
    (fun k => lineExact (fun i => dec ((W k).p.getD i.val 0)) (fun i => dec ((W k).m.getD i.val 0))
      (fun i => dec ((W k).g.getD i.val 0)) (fun i => dec ((W k).s.getD i.val 0)))
    (fun k i => U (cell (L/n) i) (clock τ k)) K A M 1 (32 * (1/2^53 * M)) eps0
    (fun k => lineDefect (τ k) (L/n) D0 a0 A B2 B4 Btt ω) le_rfl
    (by have : 0 ≤ M := by linarith
        positivity) he0 δ0
    (fun k hk v hv fv bv => by
      have at' (i : Fin n) : (lineStep (W k) v).getD i.val 0 =
          lineCell ((W k).p.getD i.val 0) ((W k).m.getD i.val 0) ((W k).g.getD i.val 0)
            ((W k).s.getD i.val 0) (v.getD i.val 0) (v.getD (prev i).val 0)
            (v.getD (next i).val 0) := by
        unfold lineStep
        rw [FluxWitnessP2.getD_ofFn _ i.val (by rw [hv]; exact i.isLt)]
        simp only [prev, next, hv]
      have key (i : Fin n) := by
        have g := hW k hk i
        exact line_rounding (M := M) M0 M1
          ⟨g.fp, abs_le.mpr ⟨by linarith [g.p0], by linarith [g.stable, g.m0, g.g0]⟩⟩
          ⟨g.fm, abs_le.mpr ⟨by linarith [g.m0], by linarith [g.stable, g.p0, g.g0]⟩⟩
          ⟨g.fg, abs_le.mpr ⟨by linarith [g.g0], by linarith [g.stable, g.m0, g.p0]⟩⟩
          ⟨g.fs, g.source.trans AM⟩ ⟨fv i, bv i⟩ ⟨fv (prev i), bv (prev i)⟩
          ⟨fv (next i), bv (next i)⟩
      refine ⟨by simpa [lineStep] using hv, fun i => ?_, fun i => ?_⟩
      · rw [at' i]
        exact (key i).1
      · unfold val
        rw [at' i]
        exact (key i).2)
    (fun k hk v v' e _ _ he i => by
      have g := hW k hk i
      exact line_stable _ _ _ _ v v' e he i g.p0 g.m0 g.g0 g.stable)
    (fun k hk i => by
      have tk := time k hk.le
      have tk1 := time (k+1) hk
      have next1 : clock τ (k+1) = clock τ k + τ k := Finset.sum_range_succ _ _
      have g := hW k hk i
      obtain ⟨x, hx⟩ : ∃ x, x = cell (L/n) i := ⟨_, rfl⟩
      rw [← hx] at g
      have s1 := taylor_second (fun y => U y (clock τ k)) _ _ _ _ x (L/n) B4 hh.le (sol.d1 _ tk)
        (sol.d2 _ tk) (sol.d3 _ tk) (sol.d4 _ tk) (fun y => sol.b4 y _ tk)
      have r1 := taylor_one (fun y => U y (clock τ k)) _ _ x (L/n) B2 hh.le
        (fun y _ => sol.d1 _ tk y) (fun y _ => sol.d2 _ tk y) (fun y _ => sol.b2 y _ tk)
      have l1 := taylor_left (fun y => U y (clock τ k)) _ _ x (L/n) B2 hh.le (sol.d1 _ tk)
        (sol.d2 _ tk) (fun y => sol.b2 y _ tk)
      have inside (s : ℝ) (hs : s ∈ Icc (clock τ k) (clock τ k + τ k)) : s ∈ Icc 0 T :=
        ⟨tk.1.trans hs.1, hs.2.trans (by rw [← next1]; exact tk1.2)⟩
      have t1 := taylor_one (fun s => U x s) _ _ (clock τ k) (τ k) Btt (hτ k)
        (fun s hs => sol.dt x s (inside s hs)) (fun s hs => sol.dtt x s (inside s hs))
        (fun s hs => sol.btt x s (inside s hs))
      have tr := line_truncation _ _ _ _ _ _ _ _ _ _ _ _ (τ k) (L/n) B2 B4 Btt D0 a0 hh (hτ k)
        (hD x _ tk).1 (hD x _ tk).2 (ha x _ tk).1 (ha x _ tk).2.1 (ha x _ tk).2.2 B20 B40 s1 r1 l1 t1
        (sol.eq x _ tk)
      have nb1 := next_value (fun y => U y (clock τ k)) L (fun y => sol.per _ y) i
      have nb2 := prev_value' (fun y => U y (clock τ k)) L (fun y => sol.per _ y) i
      unfold lineExact
      dsimp only at nb1 nb2 ⊢
      rw [nb1, nb2, next1, ← hx]
      have z0 := sol.size x _ tk
      have z1 := sol.size (x + L/n) _ tk
      have z2 := sol.size (x - L/n) _ tk
      obtain ⟨P, hP⟩ : ∃ P, P = dec ((W k).p.getD i.val 0) := ⟨_, rfl⟩
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = dec ((W k).m.getD i.val 0) := ⟨_, rfl⟩
      obtain ⟨G, hG⟩ : ∃ G, G = dec ((W k).g.getD i.val 0) := ⟨_, rfl⟩
      obtain ⟨S, hS⟩ : ∃ S, S = dec ((W k).s.getD i.val 0) := ⟨_, rfl⟩
      have g1 := g.gp
      have g2 := g.gm
      have g3 := g.gg
      have g4 := g.gs
      rw [← hP] at g1 ⊢
      rw [← hQ] at g2 ⊢
      rw [← hG] at g3 ⊢
      rw [← hS] at g4 ⊢
      obtain ⟨P', hP'⟩ : ∃ P', P' = τ k * (D x (clock τ k)/(L/n)^2 + am x (clock τ k)/(L/n)) :=
        ⟨_, rfl⟩
      obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = τ k * (D x (clock τ k)/(L/n)^2 + ap x (clock τ k)/(L/n)) :=
        ⟨_, rfl⟩
      rw [← hP'] at g1 tr
      rw [← hQ'] at g2 tr
      have q1 : |(P - P') * (U (x + L/n) (clock τ k) - U x (clock τ k))| ≤ ω * (2 * A) := by
        rw [abs_mul]
        exact mul_le_mul g1 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hω
      have q2 : |(Q - Q') * (U x (clock τ k) - U (x - L/n) (clock τ k))| ≤ ω * (2 * A) := by
        rw [abs_mul]
        exact mul_le_mul g2 ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) hω
      have q3 : |(G - τ k * κ x (clock τ k)) * U x (clock τ k)| ≤ ω * A := by
        rw [abs_mul]
        exact mul_le_mul g3 z0 (abs_nonneg _) hω
      unfold lineDefect
      rw [abs_le] at tr q1 q2 q3 g4 ⊢
      obtain ⟨tr1, tr2⟩ := tr
      obtain ⟨q11, q12⟩ := q1
      obtain ⟨q21, q22⟩ := q2
      obtain ⟨q31, q32⟩ := q3
      obtain ⟨g41, g42⟩ := g4
      constructor <;> linarith)
    (fun k hk i => sol.size _ _ (time k hk)) u hs hfin (fun i => by simpa [clock] using hinit i)
    (by
      rw [one_pow, one_mul, ← hE, total, hM]
      linarith) K le_rfl
  rw [← steps_eq, one_pow, one_mul, ← hE, total] at main
  exact main

end FluxWitnessP7
