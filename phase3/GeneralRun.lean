import GeneralSolver
import WideBridge
import StepRounding
import StepAgreement

/-! The floating-point program follows the rounded scheme, for any grid size, any diffusivity and
any sequence of stable timesteps, and its rounding error over `K` steps is bounded. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP3
open heat_1d.FiniteGrid
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.BinaryInterchange.FloatFormat
open FluxWitnessP2 (dec Fin64)

/-- Stored diffusivity `d` and stored squared spacing `q`: finite, and of any ordinary size. -/
structure Params (d q : Float) : Prop where
  fd : Fin64 d
  fq : Fin64 q
  d0 : 0 ≤ dec d
  d1 : dec d ≤ 2 ^ 200
  q0 : 1 / 2 ^ 200 ≤ dec q
  q1 : dec q ≤ 2 ^ 200

/-- A stored timestep: finite, not negative, of any ordinary size, and within the stability limit. -/
structure Step (d q τ : Float) : Prop where
  ft : Fin64 τ
  t0 : 0 ≤ dec τ
  t1 : dec τ ≤ 2 ^ 200
  stable : 2 * dec d * dec τ ≤ dec q

/-- One binary64 rounding. -/
noncomputable abbrev Rd (x : ℝ) : ℝ := Model.roundAt binary64 x

theorem Rd_idem (x : ℝ) : Rd (Rd x) = Rd x :=
  Model.roundAt_of_genericFormat binary64 (Model.genericFormat_roundAt binary64 x)

theorem Rd_law (x : ℝ) : |Rd x - x| ≤ 1/2^53 * |x| + 1/2^500 := by
  have h := heat_rounding_b64.binary64_round_error_law x
  have e1 : (2:ℝ) ^ (-53 : ℤ) = 1/2^53 := by
    rw [zpow_neg]
    norm_num
  have e2 : (2:ℝ) ^ (-1075 : ℤ) ≤ 1/2^500 := by
    have h1 := heat_rounding_b64.two_zpow_le (-1075) (-500) (by norm_num)
    have h2 : (2:ℝ) ^ (-500 : ℤ) = 1/2^500 := by
      rw [zpow_neg, one_div]
      rfl
    linarith
  rw [e1] at h
  linarith

/-- Halving a stored double is exact, apart from the subnormal range. -/
theorem Rd_half (x : ℝ) (hx : Rd x = x) : |Rd (x / 2) - x / 2| ≤ 1/2^500 := by
  by_cases hbig : (2 : ℝ) ^ (-1021 : ℤ) ≤ |x|
  · have h : Rd (x / 2) = x / 2 := heat_rounding_b64.half_exact x hx hbig
    rw [h, sub_self, abs_zero]
    positivity
  · have h : |Rd (x / 2) - x / 2| ≤ (2:ℝ) ^ (-53 : ℤ) * |x / 2| + (2:ℝ) ^ (-1075 : ℤ) :=
      heat_rounding_b64.binary64_round_error_law (x / 2)
    have hs : |x| < (2 : ℝ) ^ (-1021 : ℤ) := not_le.mp hbig
    have h1 := heat_rounding_b64.two_zpow_le (-1021) (-501) (by norm_num)
    have h2 := heat_rounding_b64.two_zpow_le (-1075) (-501) (by norm_num)
    have h3 : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 := by
      have := heat_rounding_b64.two_zpow_le (-53) 0 (by norm_num)
      simpa using this
    have h4 : (2 : ℝ) ^ (-501 : ℤ) = 1/2^501 := by
      rw [zpow_neg, one_div]
      rfl
    have h5 : |x / 2| = |x| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have h6 := mul_le_of_le_one_left (abs_nonneg (x / 2)) h3
    have h7 : (1:ℝ)/2^500 = 1/2^501 + 1/2^501 := by
      rw [show (2:ℝ)^501 = 2^500 * 2 from pow_succ _ _]
      ring
    rw [h4] at h1 h2
    have h8 : |x / 2| ≤ 1/2^501 := by
      rw [h5]
      exact (half_le_self (abs_nonneg x)).trans (hs.le.trans h1)
    rw [h7]
    exact h.trans (add_le_add (h6.trans h8) h2)

theorem setting {d q τ : Float} {M : ℝ} (p : Params d q) (st : Step d q τ)
    (hM : 1/2^100 ≤ M) :
    Setting Rd (1/2^53) (1/2^500) M (dec d) (dec τ) (dec q) where
  u0 := by positivity
  u1 := by norm_num
  η0 := by positivity
  law := Rd_law
  M0 := le_trans (by positivity) hM
  D0 := p.d0
  τ0 := st.t0
  q0 := lt_of_lt_of_le (by positivity) p.q0
  stable := st.stable
  small := by
    have h1 : (dec q + dec τ + 10) * (1/2^500) ≤ (2^200 + 2^200 + 10) * (1/2^500) :=
      mul_le_mul_of_nonneg_right (by linarith [p.q1, st.t1]) (by positivity)
    have h2 : (1:ℝ)/2^53 * (1/2^100) / 100 ≤ 1/2^53 * M / 100 := by
      have := mul_le_mul_of_nonneg_left hM (by positivity : (0:ℝ) ≤ 1/2^53)
      linarith
    have h3 : ((2:ℝ)^200 + 2^200 + 10) * (1/2^500) ≤ 1/2^53 * (1/2^100) / 100 := by norm_num
    linarith

/-- One Euler expression of the program is the rounded real expression, and is finite. -/
theorem euler_float {d l c r τ q : Float} {M : ℝ} (p : Params d q) (st : Step d q τ)
    (s : Setting Rd (1/2^53) (1/2^500) M (dec d) (dec τ) (dec q)) (hM : M ≤ 2 ^ 101)
    (fl : Fin64 l) (fc : Fin64 c) (fr : Fin64 r)
    (hl : |dec l| ≤ M) (hc : |dec c| ≤ M) (hr : |dec r| ≤ M) :
    Fin64 (euler d l c r τ q) ∧
      dec (euler d l c r τ q) =
        roundedEuler Rd (dec d) (dec q) (dec τ) (dec l) (dec c) (dec r) := by
  obtain ⟨-, b1, b2, b3, b5, b6⟩ := euler_rounding s _ _ _ hl hc hr
  have hq := s.q0
  have big : (2:ℝ) ^ 101 * 5 ≤ 2 ^ 900 := by norm_num
  -- 2.0 * c is exact
  obtain ⟨f0, d0⟩ := mul_ok 2.0 c FluxWitnessP2.two_ok.1 fc (by
    rw [FluxWitnessP2.two_ok.2, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [s.M0])
  have dbl : Model.roundAt binary64 (2 * dec c) = 2 * dec c :=
    heat_rounding.c1_double_grid_exact _ (FluxWitnessP2.rep c fc)
  rw [FluxWitnessP2.two_ok.2, FluxWitnessP2.R, dbl] at d0
  obtain ⟨f1, d1⟩ := sub_ok r (2.0 * c) fr f0 (by rw [d0]; linarith [s.M0])
  rw [d0] at d1
  obtain ⟨f2, d2⟩ := add_ok (r - 2.0 * c) l f1 fl (by rw [d1]; linarith)
  rw [d1] at d2
  -- the quotient by a small squared spacing is large, but far from overflow
  have hquot : |Rd (Rd (dec r - 2 * dec c) + dec l) / dec q| ≤ 5 * 2 ^ 301 := by
    rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
    have h := mul_le_mul_of_nonneg_left p.q0 (by positivity : (0:ℝ) ≤ 5 * 2 ^ 301)
    have e : (5:ℝ) * 2 ^ 301 * (1 / 2 ^ 200) = 5 * 2 ^ 101 := by norm_num
    rw [e] at h
    linarith
  obtain ⟨f3, d3⟩ := div_ok (r - 2.0 * c + l) q f2 p.fq hq.ne' (by
    rw [d2]
    exact hquot.trans (by norm_num))
  rw [d2] at d3
  have hx3 : |Rd (Rd (Rd (dec r - 2 * dec c) + dec l) / dec q)| ≤ 2 ^ 310 := by
    have h := Rd_law (Rd (Rd (dec r - 2 * dec c) + dec l) / dec q)
    have h' := abs_add_le (Rd (Rd (Rd (dec r - 2 * dec c) + dec l) / dec q) -
      Rd (Rd (dec r - 2 * dec c) + dec l) / dec q) (Rd (Rd (dec r - 2 * dec c) + dec l) / dec q)
    rw [sub_add_cancel] at h'
    have h2 := mul_le_mul_of_nonneg_left hquot (by positivity : (0:ℝ) ≤ 1/2^53)
    have h3 : (1:ℝ)/2^53 * (5 * 2 ^ 301) + 1/2^500 + 5 * 2 ^ 301 ≤ 2 ^ 310 := by norm_num
    linarith
  obtain ⟨f4, d4⟩ := mul_ok d ((r - 2.0 * c + l) / q) p.fd f3 (by
    rw [d3, abs_mul, abs_of_nonneg p.d0]
    refine (mul_le_mul p.d1 hx3 (abs_nonneg _) (by positivity)).trans ?_
    norm_num)
  rw [d3] at d4
  obtain ⟨f5, d5⟩ := mul_ok τ (d * ((r - 2.0 * c + l) / q)) st.ft f4 (by
    rw [d4]
    linarith [s.M0])
  rw [d4] at d5
  obtain ⟨f6, d6⟩ := add_ok c (τ * (d * ((r - 2.0 * c + l) / q))) fc f5 (by
    rw [d5]
    linarith [s.M0])
  rw [d5] at d6
  unfold euler roundedEuler
  exact ⟨f6, d6⟩

/-- Real value of cell `i`. -/
noncomputable def val {n : Nat} (u : Array Float) (i : Fin n) : ℝ := dec (u.getD i.val 0)

/-- Every cell of the array is finite. -/
def AllFinite (n : Nat) (u : Array Float) : Prop := ∀ i : Fin n, Fin64 (u.getD i.val 0)

theorem stage_cell {n : Nat} (d : Float) (u : Array Float) (hs : u.size = n) (τ q : Float)
    (i : Fin n) :
    (stage d u τ q).getD i.val 0 =
      euler d (u.getD (left i).val 0) (u.getD i.val 0) (u.getD (right i).val 0) τ q := by
  have hr : (right i).val = min (i.val + 1) (u.size - 1) := by
    have := i.isLt
    unfold right
    split_ifs <;> simp_all <;> omega
  unfold stage
  rw [FluxWitnessP2.getD_ofFn _ i.val (by rw [hs]; exact i.isLt), hr]
  rfl

theorem heun_cell {n : Nat} (d : Float) (u : Array Float) (hs : u.size = n) (τ q : Float)
    (i : Fin n) :
    (heun d τ q u).getD i.val 0 =
      0.5 * u.getD i.val 0 + 0.5 * (stage d (stage d u τ q) τ q).getD i.val 0 := by
  unfold heun
  rw [FluxWitnessP2.getD_ofFn _ i.val (by rw [hs]; exact i.isLt)]

theorem stage_size (d : Float) (u : Array Float) (τ q : Float) :
    (stage d u τ q).size = u.size := by
  simp [stage]

theorem heun_size (d : Float) (u : Array Float) (τ q : Float) :
    (heun d τ q u).size = u.size := by
  simp [heun]

/-- **One step of the program is one step of the rounded scheme, on any grid.** -/
theorem heun_float {n : Nat} {d q τ : Float} {M : ℝ} (p : Params d q) (st : Step d q τ)
    (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2 ^ 100) (u : Array Float) (hs : u.size = n)
    (hf : AllFinite n u) (hu : ∀ i : Fin n, |val u i| ≤ M) :
    AllFinite n (heun d τ q u) ∧
      ∀ i : Fin n, val (heun d τ q u) i = roundedHeun Rd (dec d) (dec q) (dec τ) (val u) i := by
  have s := setting p st hM0
  have hMpos : 0 ≤ M := s.M0
  have hsmall : 43/4 * (1/2^53 * M) ≤ M / 1000 := by
    have : (43/4 * (1/2^53) : ℝ) ≤ 1/1000 := by norm_num
    nlinarith
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℝ, w = fun j =>
    roundedEuler Rd (dec d) (dec q) (dec τ) (val u (left j)) (val u j) (val u (right j)) := ⟨_, rfl⟩
  have st1 (j : Fin n) : Fin64 ((stage d u τ q).getD j.val 0) ∧
      dec ((stage d u τ q).getD j.val 0) = w j := by
    rw [stage_cell d u hs, hw]
    exact euler_float p st s (hM1.trans (by norm_num)) (hf _) (hf _) (hf _) (hu _) (hu _) (hu _)
  have bw (j : Fin n) : |w j| ≤ M + 43/4 * (1/2^53 * M) := by
    have h1 := (euler_rounding s _ _ _ (hu (left j)) (hu j) (hu (right j))).1
    have h2 := s.exactEuler_bound _ _ _ M (hu (left j)) (hu j) (hu (right j))
    have h3 := abs_add_le (w j - exactEuler (dec d) (dec q) (dec τ) (val u (left j)) (val u j)
      (val u (right j))) (exactEuler (dec d) (dec q) (dec τ) (val u (left j)) (val u j)
      (val u (right j)))
    rw [sub_add_cancel] at h3
    rw [hw] at h3 ⊢
    linarith
  have hs1 : (stage d u τ q).size = n := (stage_size _ _ _ _).trans hs
  have key (i : Fin n) : Fin64 ((heun d τ q u).getD i.val 0) ∧
      dec ((heun d τ q u).getD i.val 0) =
        roundedHeun Rd (dec d) (dec q) (dec τ) (val u) i := by
    obtain ⟨t, ht⟩ : ∃ t, t = roundedEuler Rd (dec d) (dec q) (dec τ)
      (w (left i)) (w i) (w (right i)) := ⟨_, rfl⟩
    have grown : M + 43/4 * (1/2^53 * M) ≤ 2 ^ 101 := by
      have : (2:ℝ)^100 + 2^100/1000 ≤ 2^101 := by norm_num
      linarith
    obtain ⟨f2, d2⟩ : Fin64 ((stage d (stage d u τ q) τ q).getD i.val 0) ∧
        dec ((stage d (stage d u τ q) τ q).getD i.val 0) = t := by
      rw [stage_cell d _ hs1]
      have h := euler_float p st s.grow grown (st1 (left i)).1 (st1 i).1 (st1 (right i)).1
        (by rw [(st1 _).2]; exact bw _) (by rw [(st1 _).2]; exact bw _)
        (by rw [(st1 _).2]; exact bw _)
      rw [(st1 (left i)).2, (st1 i).2, (st1 (right i)).2, ← ht] at h
      exact h
    have bt : |t| ≤ 2 * M := by
      have h1 := (euler_rounding s.grow _ _ _ (bw (left i)) (bw i) (bw (right i))).1
      have h2 := s.grow.exactEuler_bound _ _ _ _ (bw (left i)) (bw i) (bw (right i))
      have h3 := abs_add_le (t - exactEuler (dec d) (dec q) (dec τ) (w (left i)) (w i) (w (right i)))
        (exactEuler (dec d) (dec q) (dec τ) (w (left i)) (w i) (w (right i)))
      rw [sub_add_cancel] at h3
      rw [← ht] at h1
      have h4 : 43/4 * (1/2^53 * (M + 43/4 * (1/2^53 * M))) ≤ M / 100 := by
        have : (43/4 * (1/2^53) : ℝ) ≤ 1/1000 := by norm_num
        nlinarith
      linarith
    have bigM : M ≤ 2 ^ 100 := hM1
    have cap : (2:ℝ) ^ 100 * 8 + 8 ≤ 2 ^ 900 := by norm_num
    have hhalf (x : ℝ) : (1/2 : ℝ) * x = x / 2 := by ring
    have habs (x : ℝ) : |x / 2| = |x| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have bu : |dec (u.getD i.val 0)| ≤ M := hu i
    obtain ⟨fa, da⟩ := mul_ok 0.5 (u.getD i.val 0) FluxWitnessP2.half_ok.1 (hf i)
      (by rw [FluxWitnessP2.half_ok.2, hhalf, habs]; linarith)
    obtain ⟨fb, db⟩ := mul_ok 0.5 _ FluxWitnessP2.half_ok.1 f2
      (by rw [FluxWitnessP2.half_ok.2, hhalf, habs, d2]; linarith)
    rw [FluxWitnessP2.half_ok.2, hhalf] at da db
    rw [d2] at db
    have rnd (x B : ℝ) (hx : |x| ≤ B) : |Rd x| ≤ 2 * B + 1 := by
      have h := Rd_law x
      have h' := abs_add_le (Rd x - x) x
      rw [sub_add_cancel] at h'
      have h1 : 1/2^53 * |x| ≤ 1 * |x| :=
        mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg x)
      have h2 : (1:ℝ)/2^500 ≤ 1 := by norm_num
      linarith
    have ba := rnd (dec (u.getD i.val 0) / 2) M (by rw [habs]; linarith)
    have bb := rnd (t / 2) M (by rw [habs]; linarith)
    obtain ⟨fc, dc⟩ := add_ok _ _ fa fb (by
      rw [da, db]
      exact (abs_add_le _ _).trans (by linarith))
    rw [da, db] at dc
    rw [heun_cell d u hs]
    refine ⟨fc, dc.trans ?_⟩
    rw [ht, hw]
    rfl
  exact ⟨fun i => (key i).1, fun i => (key i).2⟩

/-- Diffusivity seen by the scheme when the squared spacing is stored as `q`. -/
noncomputable def effD (d q : Float) (h : ℝ) : ℝ := effectiveDiffusivity (dec d) h (dec q)

/-- **Rounding error of the program over `K` steps, for any grid and any stable timesteps.**
`A` bounds the starting data and `M` is any slightly larger range. The program is compared with
the same scheme carried out in exact arithmetic. -/
theorem run_rounding {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat) (p : Params d q)
    (st : ∀ k, k < K → Step d q (τ k)) (u : Array Float) (hs : u.size = n) (hf : AllFinite n u)
    (h A M : ℝ) (hh : 0 < h) (hA : ∀ i : Fin n, |val u i| ≤ A)
    (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2 ^ 100) (margin : A + K * (12 * (1/2^53 * M)) ≤ M) :
    ∀ k, k ≤ K → (run d q τ k u).size = n ∧ AllFinite n (run d q τ k u) ∧
      ∀ i : Fin n, |val (run d q τ k u) i -
          evolve (effD d q h) h (fun j => dec (τ j)) (val u) k i| ≤ k * (12 * (1/2^53 * M)) := by
  have hδ : 0 ≤ 12 * (1/2^53 * M) := by
    have : (0:ℝ) ≤ M := le_trans (by positivity) hM0
    positivity
  have hq : 0 < dec q := lt_of_lt_of_le (by positivity) p.q0
  have hD : 0 ≤ effD d q h := effectiveDiffusivity_nonnegative _ _ _ p.d0 hq.le
  have cfl (k : Nat) (hk : k < K) : 2 * effD d q h * dec (τ k) ≤ h * h :=
    effective_CFL _ _ _ _ hq (st k hk).stable
  have main : ∀ k, k ≤ K → ((run d q τ k u).size = n ∧ AllFinite n (run d q τ k u) ∧
      ∀ i : Fin n, |val (run d q τ k u) i -
          evolve (effD d q h) h (fun j => dec (τ j)) (val u) k i| ≤ k * (12 * (1/2^53 * M))) ∧
      Bounded (-A) A (evolve (effD d q h) h (fun j => dec (τ j)) (val (n := n) u) k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨hs, hf, fun i => ?_⟩, fun i => abs_le.mp (hA i)⟩
      simp [run, evolve]
    | succ k ih =>
      intro hk
      obtain ⟨⟨hsz, hfin, herr⟩, hrange⟩ := ih (by omega)
      have stk := st k (by omega)
      have hkK : (k:ℝ) * (12 * (1/2^53 * M)) ≤ K * (12 * (1/2^53 * M)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ K)) hδ
      have hv (i : Fin n) : |val (run d q τ k u) i| ≤ M := by
        have h1 := abs_add_le (val (run d q τ k u) i -
          evolve (effD d q h) h (fun j => dec (τ j)) (val u) k i)
          (evolve (effD d q h) h (fun j => dec (τ j)) (val u) k i)
        rw [sub_add_cancel] at h1
        linarith [herr i, abs_le.mpr (hrange i)]
      obtain ⟨hf', hv'⟩ := heun_float p stk hM0 hM1 _ hsz hfin hv
      refine ⟨⟨(heun_size _ _ _ _).trans hsz, hf', fun i => ?_⟩,
        heun_bounded _ _ _ _ _ _ hh hD stk.t0 (cfl k (by omega)) hrange⟩
      have h1 := heun_rounding (setting p stk hM0) (val (run d q τ k u)) hv Rd_idem
        (fun j => FluxWitnessP2.rep _ (hfin j)) Rd_half i
      rw [storedHeun_eq _ _ h _ _ hh.ne' hq.ne'] at h1
      have h2 := abs_le.mpr (heun_difference_bounded (effD d q h) (dec (τ k)) h
        (k * (12 * (1/2^53 * M))) (val (run d q τ k u))
        (evolve (effD d q h) h (fun j => dec (τ j)) (val u) k)
        hh hD stk.t0 (cfl k (by omega)) (fun j => abs_le.mp (herr j)) i)
      have h3 := abs_add_le
        (roundedHeun Rd (dec d) (dec q) (dec (τ k)) (val (run d q τ k u)) i -
          heat_1d.FiniteGrid.heun (effD d q h) (dec (τ k)) h (val (run d q τ k u)) i)
        (heat_1d.FiniteGrid.heun (effD d q h) (dec (τ k)) h (val (run d q τ k u)) i -
          heat_1d.FiniteGrid.heun (effD d q h) (dec (τ k)) h
            (evolve (effD d q h) h (fun j => dec (τ j)) (val u) k) i)
      rw [sub_add_sub_cancel] at h3
      change |val (heun d (τ k) q (run d q τ k u)) i -
        heat_1d.FiniteGrid.heun (effD d q h) (dec (τ k)) h
          (evolve (effD d q h) h (fun j => dec (τ j)) (val u) k) i| ≤ _
      rw [hv' i]
      push_cast
      unfold effD at *
      linarith
  exact fun k hk => (main k hk).1

/-- **The same bound with no range to choose.** For starting data of size at most `A` and up to
`10^13` steps, the rounding error is at most `13 K A / 2^53`. -/
theorem run_rounding_simple {n : Nat} {d q : Float} (τ : Nat → Float) (K : Nat)
    (hK : (K:ℝ) ≤ 10^13) (p : Params d q) (st : ∀ k, k < K → Step d q (τ k))
    (u : Array Float) (hs : u.size = n) (hf : AllFinite n u) (h A : ℝ) (hh : 0 < h)
    (hA : ∀ i : Fin n, |val u i| ≤ A) (hA0 : 1/2^100 ≤ A) (hA1 : A ≤ 2 ^ 99) :
    (run d q τ K u).size = n ∧ AllFinite n (run d q τ K u) ∧
      ∀ i : Fin n, |val (run d q τ K u) i -
          evolve (effD d q h) h (fun j => dec (τ j)) (val u) K i| ≤ 13 * K * A / 2^53 := by
  have hApos : (0:ℝ) ≤ A := le_trans (by positivity) hA0
  have hKA : (K:ℝ) * A ≤ 10^13 * A := mul_le_mul_of_nonneg_right hK hApos
  have e : (K:ℝ) * (12 * (1/2^53 * (13/12 * A))) = 13 * K * A / 2^53 := by ring
  have hmargin : A + K * (12 * (1/2^53 * (13/12 * A))) ≤ 13/12 * A := by
    rw [e, show (13 * (K:ℝ) * A / 2^53) = 13/2^53 * (K * A) by ring]
    have h1 : (13:ℝ)/2^53 * (K * A) ≤ 13/2^53 * (10^13 * A) :=
      mul_le_mul_of_nonneg_left hKA (by positivity)
    have h2 : (13:ℝ)/2^53 * 10^13 ≤ 1/12 := by norm_num
    nlinarith
  have r := run_rounding τ K p st u hs hf h A (13/12 * A) hh hA (by linarith)
    (by have : (13:ℝ)/12 * 2^99 ≤ 2^100 := by norm_num
        linarith) hmargin K le_rfl
  rw [e] at r
  exact r

end FluxWitnessP3
