import LineEquation

/-! Total error for Burgers' equation `u_t + u u_x = 0` while its solution is positive and smooth.

The equation is nonlinear, so the error can grow like `exp(B1 t)`, where `B1` bounds the slope. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP7
open Set heat_grid_bridge FluxWitnessP3 FluxWitnessP6
open FluxWitnessP2 (dec Fin64)

/-- **Rounding of one cell. The number 10 is computed by Lean from the program.** -/
theorem burgers_rounding {c u l : Float} {M : ℝ} (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100)
    (hc : Fin64 c ∧ |dec c| ≤ 1/M) (hu : Fin64 u ∧ |dec u| ≤ M) (hl : Fin64 l ∧ |dec l| ≤ M) :
    Fin64 (burgersCell c u l) ∧
      |dec (burgersCell c u l) - (dec u - dec c * dec u * (dec u - dec l))| ≤
        10 * (1/2^53 * M) := by
  have h := rounding_bound [⟨1,-1,0⟩, ⟨1,1,0⟩, ⟨1,1,0⟩] [c, u, l] (formula% burgersCell) M 1 10
    hM0 hM1 ⟨⟨hc.1, by simpa [zpow_neg_one] using hc.2, by simp⟩, within_cell hu.1 hu.2,
      within_cell hl.1 hl.2, trivial⟩ (by simp [Formula.Literals]) (by decide +kernel)
  rw [zpow_one] at h
  exact_mod_cast h

/-- The step in exact arithmetic. -/
noncomputable def burgersExact {n : Nat} (c : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i - c * v i * (v i - v (prev i))

/-- Near a positive profile with small jumps `J`, distances grow by at most `1 + c J`. -/
theorem burgers_stable {n : Nat} (c J : ℝ) (hc : 0 ≤ c) (v w : Fin n → ℝ) (e : ℝ) (e0 : 0 ≤ e)
    (he : ∀ i, |v i - w i| ≤ e) (i : Fin n) (v0 : 0 ≤ v i) (v1 : c * v i ≤ 1)
    (jump : |w i - w (prev i)| ≤ J) :
    |burgersExact c v i - burgersExact c w i| ≤ (1 + c * J) * e := by
  unfold burgersExact
  rw [show v i - c * v i * (v i - v (prev i)) - (w i - c * w i * (w i - w (prev i))) =
    (1 - c * v i) * (v i - w i) + c * v i * (v (prev i) - w (prev i)) -
      c * (v i - w i) * (w i - w (prev i)) by ring]
  have p : 0 ≤ c * v i := mul_nonneg hc v0
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul (1 - c * v i), abs_mul (c * v i), abs_mul (c * (v i - w i)), abs_mul c (v i - w i),
    abs_of_nonneg p, abs_of_nonneg hc,
    abs_of_nonneg (sub_nonneg.mpr v1)]
  have h1 := mul_le_mul_of_nonneg_left (he i) (sub_nonneg.mpr v1)
  have h2 := mul_le_mul_of_nonneg_left (he (prev i)) p
  have h3 := mul_le_mul (mul_le_mul_of_nonneg_left (he i) hc) jump (abs_nonneg _) (by positivity)
  nlinarith

/-- A smooth, positive, periodic solution on `[0, T]`. -/
structure BurgersSolution (L T : ℝ) (U Ut Utt U1 U2 : ℝ → ℝ → ℝ) (m0 A B1 B2 Btt : ℝ) : Prop where
  per : ∀ t x, U (x + L) t = U x t
  dt : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => U x s) (Ut x t) t
  dtt : ∀ x, ∀ t ∈ Icc 0 T, HasDerivAt (fun s => Ut x s) (Utt x t) t
  d1 : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y => U y t) (U1 x t) x
  d2 : ∀ t ∈ Icc 0 T, ∀ x, HasDerivAt (fun y => U1 y t) (U2 x t) x
  low : ∀ x, ∀ t ∈ Icc 0 T, m0 ≤ U x t
  high : ∀ x, ∀ t ∈ Icc 0 T, U x t ≤ A
  b1 : ∀ x, ∀ t ∈ Icc 0 T, |U1 x t| ≤ B1
  b2 : ∀ x, ∀ t ∈ Icc 0 T, |U2 x t| ≤ B2
  btt : ∀ x, ∀ t ∈ Icc 0 T, |Utt x t| ≤ Btt
  eq : ∀ x, ∀ t ∈ Icc 0 T, Ut x t + U x t * U1 x t = 0

/-- Method error of one step. -/
noncomputable def burgersDefect (τ h A B2 Btt : ℝ) : ℝ := τ^2 * Btt/2 + τ * (A * h * B2/2)

set_option maxHeartbeats 800000 in
/-- **Total error of the Burgers solver, up to any time at which the solution is still smooth.**

`c k` is the stored `dt / dx` of step `k`, and `h c_k` is taken as its timestep. `E` is any number that
the error bound stays below. It must be small enough to keep the computed values positive. -/
theorem burgers_error {n : Nat} (hn : 0 < n) (K : Nat) (L T : ℝ) (hL : 0 < L)
    (U Ut Utt U1 U2 : ℝ → ℝ → ℝ) (m0 A B1 B2 Btt eps0 cmax E : ℝ)
    (sol : BurgersSolution L T U Ut Utt U1 U2 m0 A B1 B2 Btt) (m00 : 0 ≤ m0)
    (c : Nat → Float) (hc : ∀ k, k < K → Fin64 (c k) ∧ 0 ≤ dec (c k) ∧ dec (c k) ≤ cmax)
    (cfl : ∀ k, k < K → dec (c k) * (A + E) ≤ 1) (he0 : 0 ≤ eps0) (hcm : 0 ≤ cmax) (E0 : 0 ≤ E)
    (hT : clock (fun k => if k < K then L/n * dec (c k) else 0) K ≤ T)
    (u : Array Float) (hs : u.size = n) (hfin : AllFinite n u)
    (hinit : ∀ i : Fin n, |val u i - U (cell (L/n) i) 0| ≤ eps0) (hE : E ≤ m0)
    (hA0 : 1/2^100 ≤ A) (hA1 : A + E ≤ 2^100)
    (margin : Real.exp (K * (cmax * (L/n * B1))) *
      (eps0 + ∑ k ∈ Finset.range K,
        burgersDefect (if k < K then L/n * dec (c k) else 0) (L/n) A B2 Btt +
          K * (10 * (1/2^53 * (A + E)))) ≤ E) :
    (steps (fun k => burgersStep (c k)) K u).size = n ∧
      AllFinite n (steps (fun k => burgersStep (c k)) K u) ∧ ∀ i : Fin n,
        |val (steps (fun k => burgersStep (c k)) K u) i -
          U (cell (L/n) i) (clock (fun k => if k < K then L/n * dec (c k) else 0) K)| ≤
            Real.exp (K * (cmax * (L/n * B1))) * (eps0 + ∑ k ∈ Finset.range K,
              burgersDefect (if k < K then L/n * dec (c k) else 0) (L/n) A B2 Btt +
                K * (10 * (1/2^53 * (A + E)))) := by
  obtain ⟨τ, hτdef⟩ : ∃ τ : Nat → ℝ, τ = fun k => if k < K then L/n * dec (c k) else 0 := ⟨_, rfl⟩
  have τk (k : Nat) : (if k < K then L/n * dec (c k) else 0) = τ k := by rw [hτdef]
  simp only [τk] at hT margin ⊢
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : 0 < L/n := div_pos hL hn'
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA0
  have hτ (k : Nat) : 0 ≤ τ k := by
    rw [hτdef]
    dsimp only
    split_ifs with h
    · exact mul_nonneg hh.le (hc k h).2.1
    · exact le_rfl
  have mono {j k : Nat} (h : j ≤ k) : clock τ j ≤ clock τ k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => hτ j
  have c0 (k : Nat) : 0 ≤ clock τ k := Finset.sum_nonneg fun j _ => hτ j
  have time (k : Nat) (hk : k ≤ K) : clock τ k ∈ Icc 0 T := ⟨c0 k, (mono hk).trans hT⟩
  have start := time 0 (Nat.zero_le _)
  have B10 : 0 ≤ B1 := (abs_nonneg _).trans (sol.b1 0 _ start)
  have B20 : 0 ≤ B2 := (abs_nonneg _).trans (sol.b2 0 _ start)
  have Bt0 : 0 ≤ Btt := (abs_nonneg _).trans (sol.btt 0 _ start)
  have δ0 (k : Nat) : 0 ≤ burgersDefect (τ k) (L/n) A B2 Btt := by
    have := hτ k
    unfold burgersDefect
    positivity
  have size (x t : ℝ) (ht : t ∈ Icc 0 T) : |U x t| ≤ A := by
    rw [abs_of_nonneg (m00.trans (sol.low x t ht))]
    exact sol.high x t ht
  obtain ⟨g, hg⟩ : ∃ g, g = cmax * (L/n * B1) := ⟨_, rfl⟩
  rw [← hg] at margin ⊢
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have pow (k : Nat) : (1 + g)^k ≤ Real.exp (k * g) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp g]) k
  obtain ⟨X, hX⟩ : ∃ X, X = eps0 + ∑ k ∈ Finset.range K, burgersDefect (τ k) (L/n) A B2 Btt := ⟨_, rfl⟩
  rw [← hX] at margin ⊢
  have X0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg he0 (Finset.sum_nonneg fun j _ => δ0 j)
  have ε0 : 0 ≤ 10 * (1/2^53 * (A + E)) := by positivity
  have M0 : 1/2^100 ≤ A + E := by linarith
  have Mpos : 0 < A + E := by linarith
  have main := near_error (n := n) (fun k => burgersStep (c k)) (fun k => burgersExact (dec (c k)))
    (fun k i => U (cell (L/n) i) (clock τ k)) K A E (1 + g) (10 * (1/2^53 * (A + E))) eps0
    (fun k => burgersDefect (τ k) (L/n) A B2 Btt) (by linarith) ε0 he0 δ0
    (fun k hk v hv fv bv => by
      have at' (i : Fin n) : (burgersStep (c k) v).getD i.val 0 =
          burgersCell (c k) (v.getD i.val 0) (v.getD (prev i).val 0) := by
        unfold burgersStep
        rw [FluxWitnessP2.getD_ofFn _ i.val (by rw [hv]; exact i.isLt)]
        simp only [prev, hv]
      have ck : |dec (c k)| ≤ 1/(A + E) := by
        rw [abs_of_nonneg (hc k hk).2.1, le_div_iff₀ Mpos]
        exact cfl k hk
      have key (i : Fin n) := burgers_rounding (M := A + E) M0 hA1 ⟨(hc k hk).1, ck⟩ ⟨fv i, bv i⟩
        ⟨fv (prev i), bv (prev i)⟩
      refine ⟨by simpa [burgersStep] using hv, fun i => ?_, fun i => ?_⟩
      · rw [at' i]
        exact (key i).1
      · unfold val
        rw [at' i]
        exact (key i).2)
    (fun k hk v e e0 eE he i => by
      have tk := time k hk.le
      obtain ⟨x, hx⟩ : ∃ x, x = cell (L/n) i := ⟨_, rfl⟩
      have low := sol.low x _ tk
      have high := sol.high x _ tk
      have hi := abs_le.mp (he i)
      rw [← hx] at hi
      have v0 : 0 ≤ v i := by linarith [hi.1]
      have v1 : dec (c k) * v i ≤ 1 :=
        (mul_le_mul_of_nonneg_left (by linarith [hi.2] : v i ≤ A + E) (hc k hk).2.1).trans (cfl k hk)
      have nb := prev_value' (fun y => U y (clock τ k)) L (fun y => sol.per _ y) i
      have jump : |U (cell (L/n) i) (clock τ k) - U (cell (L/n) (prev i)) (clock τ k)| ≤
          L/n * B1 := by
        rw [nb]
        have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := fun y => U y (clock τ k))
          (s := univ) (C := B1) (fun y _ => (sol.d1 _ tk y).differentiableAt)
          (fun y _ => by
            rw [(sol.d1 _ tk y).deriv]
            exact sol.b1 y _ tk) convex_univ (mem_univ (cell (L/n) i - L/n)) (mem_univ (cell (L/n) i))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel, abs_of_pos hh] at h
        linarith
      refine (burgers_stable (dec (c k)) (L/n * B1) (hc k hk).2.1 v _ e e0 he i v0 v1 jump).trans ?_
      have : dec (c k) * (L/n * B1) ≤ g := by
        rw [hg]
        exact mul_le_mul_of_nonneg_right (hc k hk).2.2 (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) e0)
    (fun k hk i => by
      have tk := time k hk.le
      have tk1 := time (k+1) hk
      have next1 : clock τ (k+1) = clock τ k + τ k := Finset.sum_range_succ _ _
      have τc : τ k = L/n * dec (c k) := by
        rw [hτdef]
        exact ite_eq_left hk
      obtain ⟨x, hx⟩ : ∃ x, x = cell (L/n) i := ⟨_, rfl⟩
      have nb := prev_value' (fun y => U y (clock τ k)) L (fun y => sol.per _ y) i
      unfold burgersExact
      dsimp only
      rw [nb, next1, ← hx]
      have l1 := taylor_left (fun y => U y (clock τ k)) _ _ x (L/n) B2 hh.le (sol.d1 _ tk)
        (sol.d2 _ tk) (fun y => sol.b2 y _ tk)
      have inside (s : ℝ) (hs : s ∈ Icc (clock τ k) (clock τ k + τ k)) : s ∈ Icc 0 T :=
        ⟨tk.1.trans hs.1, hs.2.trans (by rw [← next1]; exact tk1.2)⟩
      have t1 := taylor_one (fun s => U x s) _ _ (clock τ k) (τ k) Btt (hτ k)
        (fun s hs => sol.dt x s (inside s hs)) (fun s hs => sol.dtt x s (inside s hs))
        (fun s hs => sol.btt x s (inside s hs))
      have eq := sol.eq x _ tk
      obtain ⟨U0, h0⟩ : ∃ r, r = U x (clock τ k) := ⟨_, rfl⟩
      obtain ⟨Ul, h1⟩ : ∃ r, r = U (x - L/n) (clock τ k) := ⟨_, rfl⟩
      obtain ⟨Un, h2⟩ : ∃ r, r = U x (clock τ k + τ k) := ⟨_, rfl⟩
      obtain ⟨s, h3⟩ : ∃ r, r = U1 x (clock τ k) := ⟨_, rfl⟩
      obtain ⟨r, h4⟩ : ∃ r, r = Ut x (clock τ k) := ⟨_, rfl⟩
      have b0 := size x _ tk
      rw [← h0, ← h1, ← h3] at l1
      rw [← h0, ← h2, ← h4] at t1
      rw [← h0, ← h3, ← h4] at eq
      rw [← h0] at b0
      rw [← h0, ← h1, ← h2]
      have e : U0 - dec (c k) * U0 * (U0 - Ul) - Un =
          dec (c k) * U0 * (Ul - U0 + L/n * s) - (Un - U0 - τ k * r) := by
        rw [show r = -(U0 * s) by linarith, τc]
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have q : |dec (c k) * U0 * (Ul - U0 + L/n * s)| ≤ dec (c k) * A * (B2 * (L/n)^2/2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hc k hk).2.1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left b0 (hc k hk).2.1) l1 (abs_nonneg _)
          (mul_nonneg (hc k hk).2.1 A0.le)
      have same : dec (c k) * A * (B2 * (L/n)^2/2) = τ k * (A * (L/n) * B2/2) := by
        rw [τc]
        ring
      rw [same] at q
      unfold burgersDefect
      linarith)
    (fun k hk i => size _ _ (time k hk)) u hs hfin (fun i => by simpa [clock] using hinit i)
    (by
      rw [← hX]
      exact (mul_le_mul_of_nonneg_right (pow K) (by positivity)).trans margin) K le_rfl
  rw [← steps_eq, ← hX] at main
  obtain ⟨m1, m2, m3⟩ := main
  exact ⟨m1, m2, fun i =>
    (m3 i).trans (mul_le_mul_of_nonneg_right (pow K) (by positivity))⟩

end FluxWitnessP7
