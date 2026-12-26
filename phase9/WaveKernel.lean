import SquareSum

/-! Stability of the three-point scheme for the wave equation, in the largest-value norm.

One step is `u (k+2) = S (u (k+1)) - u k` with `S v i = 2 (1 - a) v i + a (v (i+1) + v (i-1))`. The
functions live on all integers. For `0 ≤ a ≤ 1` the response to one unit push has no negative
value, and its values add up to the number of steps. -/

set_option autoImplicit false

namespace FluxWitnessP9
open LaurentPolynomial Finset

/-- The sum over neighbours in one step. -/
def spread (a : ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ := 2 * (1 - a) * v i + a * (v (i+1) + v (i-1))

/-- Shift by `n` places, as a linear map. -/
def shiftMap (n : ℤ) : Module.End ℝ (ℤ → ℝ) where
  toFun v := fun i => v (i + n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Laurent polynomials act on functions: `T` is the shift. -/
noncomputable def act : ℝ[T;T⁻¹] →ₐ[ℝ] Module.End ℝ (ℤ → ℝ) :=
  AddMonoidAlgebra.lift ℝ (Module.End ℝ (ℤ → ℝ)) ℤ
    { toFun := fun n => shiftMap n.toAdd
      map_one' := by
        ext v i
        simp [shiftMap]
      map_mul' := fun m n => by
        ext v i
        simp only [shiftMap, toAdd_mul, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
        congr 1
        ring }

theorem act_T (n : ℤ) : act (T n) = shiftMap n := by
  unfold act T
  rw [AddMonoidAlgebra.lift_single]
  simp

/-- The propagator: the response after `k` further steps. -/
noncomputable def push (a : ℝ) : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, v => v
  | 1, v => spread a v
  | k+2, v => fun i => spread a (push a (k+1) v) i - push a k v i

theorem spread_act (c s a : ℝ) (hc : c^2 = 1 - a) (hs : s^2 = a) (v : ℤ → ℝ) :
    act (algebraMap ℝ _ (2 * c^2) + algebraMap ℝ _ (s^2) * (T 1 + T (-1))) v = spread a v := by
  funext i
  rw [hc, hs]
  obtain ⟨b, hb⟩ : ∃ b, b = 2 * (1 - a) := ⟨_, rfl⟩
  rw [← hb]
  rw [map_add, map_mul act, map_add act, act_T, act_T, AlgHom.commutes, AlgHom.commutes]
  unfold spread
  rw [← hb]
  simp only [shiftMap, LinearMap.add_apply, Module.End.mul_apply, Module.algebraMap_end_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

theorem push_act (c s a : ℝ) (hc : c^2 = 1 - a) (hs : s^2 = a) (v : ℤ → ℝ) (k : ℕ) :
    push a k v = act (cheb (algebraMap ℝ ℝ[T;T⁻¹] (2 * c^2) +
      algebraMap ℝ _ (s^2) * (T 1 + T (-1))) k) v := by
  have key : ∀ k, push a k v = act (cheb (algebraMap ℝ ℝ[T;T⁻¹] (2 * c^2) +
        algebraMap ℝ _ (s^2) * (T 1 + T (-1))) k) v ∧
      push a (k+1) v = act (cheb (algebraMap ℝ ℝ[T;T⁻¹] (2 * c^2) +
        algebraMap ℝ _ (s^2) * (T 1 + T (-1))) (k+1)) v := by
    intro k
    induction k with
    | zero =>
      constructor
      · simp [push, cheb]
      · simp only [push, cheb]
        exact (spread_act c s a hc hs v).symm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show (fun i => spread a (push a (k+1) v) i - push a k v i) = _
      simp only [cheb]
      rw [map_sub, map_mul, LinearMap.sub_apply, Module.End.mul_apply, ← ih.1, ← ih.2,
        spread_act c s a hc hs]
      rfl
  exact (key k).1

/-- **The propagator with explicit weights**, all of them positive multiples of squares. -/
theorem push_weights (c s a : ℝ) (hc : c^2 = 1 - a) (hs : s^2 = a) (v : ℤ → ℝ) (k : ℕ) (i : ℤ) :
    push a k v i = ∑ x ∈ antidiagonal k, ∑ j ∈ range (k+1),
      weight c s x.1 x.2 j * v (i + j - x.1) := by
  have zz : (T 1 * T (-1) : ℝ[T;T⁻¹]) = 1 := by
    rw [← T_add]
    simp
  rw [push_act c s a hc hs, cheb_weights c s (by linarith) _ _ zz, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [T_pow, T_pow, ← T_add, map_mul, act_T, AlgHom.commutes]
  simp only [Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  show v (i + _) = _
  congr 1
  ring

/-- **Largest-value bound of the propagator.** It grows like the number of steps, not faster. -/
theorem push_bound (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (v : ℤ → ℝ) (B : ℝ) (hv : ∀ i, |v i| ≤ B)
    (k : ℕ) (i : ℤ) : |push a k v i| ≤ (k + 1) * B := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (1 - a) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt a := ⟨_, rfl⟩
  have hc' : c^2 = 1 - a := by rw [hc, Real.sq_sqrt (by linarith)]
  have hs' : s^2 = a := by rw [hs, Real.sq_sqrt a0]
  rw [push_weights c s a hc' hs', ← weights_total c s (by linarith) k, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hx' := mem_antidiagonal.mp hx
  have hj' := mem_range.mp hj
  rw [abs_mul, abs_of_nonneg (weight_nonneg c s x.1 x.2 j (by omega))]
  exact mul_le_mul_of_nonneg_left (hv _) (weight_nonneg c s x.1 x.2 j (by omega))

/-- The fundamental solution: zero at the start, one unit push at place 0. -/
def fundamental (a : ℝ) : ℕ → ℤ → ℝ
  | 0 => fun _ => 0
  | 1 => fun i => if i = 0 then 1 else 0
  | k+2 => fun i => spread a (fundamental a (k+1)) i - fundamental a k i

/-- **The fundamental solution is never negative**, for every Courant number up to 1. -/
theorem fundamental_nonneg (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (k : ℕ) (i : ℤ) :
    0 ≤ fundamental a k i := by
  have key : ∀ k, fundamental a (k+1) = push a k (fundamental a 1) ∧
      fundamental a (k+2) = push a (k+1) (fundamental a 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      funext i
      simp [fundamental, push]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show (fun i => spread a (fundamental a (k+2)) i - fundamental a (k+1) i) = _
      rw [ih.1, ih.2]
      rfl
  rcases k with _ | k
  · exact le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt (1 - a) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt a := ⟨_, rfl⟩
  have hc' : c^2 = 1 - a := by rw [hc, Real.sq_sqrt (by linarith)]
  have hs' : s^2 = a := by rw [hs, Real.sq_sqrt a0]
  rw [(key k).1, push_weights c s a hc' hs']
  refine sum_nonneg fun x hx => sum_nonneg fun j hj => ?_
  have hx' := mem_antidiagonal.mp hx
  have hj' := mem_range.mp hj
  refine mul_nonneg (weight_nonneg c s x.1 x.2 j (by omega)) ?_
  simp only [fundamental]
  split_ifs <;> norm_num

/-! ### Errors of many steps -/

theorem spread_add (a : ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    spread a (fun j => v j + w j) i = spread a v i + spread a w i := by
  unfold spread
  ring

theorem spread_sub (a : ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    spread a (fun j => v j - w j) i = spread a v i - spread a w i := by
  unfold spread
  ring

theorem spread_comm (a : ℝ) (v : ℤ → ℝ) (k : ℕ) : push a k (spread a v) = spread a (push a k v) := by
  have key : ∀ k, push a k (spread a v) = spread a (push a k v) ∧
      push a (k+1) (spread a v) = spread a (push a (k+1) v) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show (fun i => spread a (push a (k+1) (spread a v)) i - push a k (spread a v) i) =
        spread a (fun i => spread a (push a (k+1) v) i - push a k v i)
      rw [ih.1, ih.2]
      funext i
      rw [spread_sub]
  exact (key k).1

theorem push_add (a : ℝ) (v w : ℤ → ℝ) (k : ℕ) :
    push a k (fun j => v j + w j) = fun i => push a k v i + push a k w i := by
  have key : ∀ k, push a k (fun j => v j + w j) = (fun i => push a k v i + push a k w i) ∧
      push a (k+1) (fun j => v j + w j) = fun i => push a (k+1) v i + push a (k+1) w i := by
    intro k
    induction k with
    | zero => exact ⟨rfl, funext fun i => spread_add a v w i⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      funext i
      show spread a (push a (k+1) _) i - push a k _ i = _
      rw [ih.1, ih.2, spread_add]
      simp only [push]
      ring
  exact (key k).1

theorem push_sub (a : ℝ) (v w : ℤ → ℝ) (k : ℕ) :
    push a k (fun j => v j - w j) = fun i => push a k v i - push a k w i := by
  have h := push_add a (fun j => v j - w j) w k
  have e : (fun j => v j - w j + w j) = v := by
    funext j
    ring
  rw [e] at h
  funext i
  rw [h]
  ring

/-- **Stability with errors in every step.** If each step adds an error of at most `F`, the error after
`K + 1` steps is at most `(K+1) E1 + K E0 + K (K+1) / 2 * F`. -/
theorem wave_stable (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) (e f : ℕ → ℤ → ℝ) (E0 E1 F : ℝ) (K : ℕ)
    (step : ∀ k, k < K → ∀ i, e (k+2) i = spread a (e (k+1)) i - e k i + f k i)
    (h0 : ∀ i, |e 0 i| ≤ E0) (h1 : ∀ i, |e 1 i| ≤ E1) (hf : ∀ k, k < K → ∀ i, |f k i| ≤ F) (i : ℤ) :
    |e (K+1) i| ≤ (K+1) * E1 + K * E0 + K * (K+1) / 2 * F := by
  -- move steps from the error to the propagator
  have move (n k : ℕ) (hk : k < K) (i : ℤ) :
      push a (n+1) (e (k+2)) i - push a n (e (k+1)) i =
        push a (n+2) (e (k+1)) i - push a (n+1) (e k) i + push a (n+1) (f k) i := by
    have e1 : e (k+2) = fun i => (fun i => spread a (e (k+1)) i - e k i) i + f k i :=
      funext fun i => step k hk i
    rw [e1, push_add, push_sub]
    dsimp only
    rw [spread_comm]
    show _ = spread a (push a (n+1) (e (k+1))) i - push a n (e (k+1)) i - _ + _
    ring
  have move0 (k : ℕ) (hk : k < K) (i : ℤ) :
      e (k+2) i = push a 1 (e (k+1)) i - push a 0 (e k) i + push a 0 (f k) i := step k hk i
  -- after `n` moves
  have all : ∀ n, n < K → ∃ r : ℤ → ℝ, (∀ i, |r i| ≤ (n+1) * (n+2) / 2 * F) ∧
      ∀ i, e (K+1) i = push a (n+1) (e (K-n)) i - push a n (e (K-n-1)) i + r i := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨push a 0 (f (K-1)), fun i => ?_, fun i => ?_⟩
      · have := hf (K-1) (by omega) i
        simp only [push]
        push_cast
        linarith
      · have h := move0 (K-1) (by omega) i
        rw [show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at h
        exact h
    | succ n ih =>
      intro hn
      obtain ⟨r, r1, r2⟩ := ih (by omega)
      refine ⟨fun i => r i + push a (n+1) (f (K-n-2)) i, fun i => ?_, fun i => ?_⟩
      · have b := push_bound a a0 a1 _ F (hf (K-n-2) (by omega)) (n+1) i
        refine (abs_add_le _ _).trans ((add_le_add (r1 i) b).trans (le_of_eq ?_))
        push_cast
        ring
      · have h := move n (K-n-2) (by omega) i
        rw [show K - n - 2 + 2 = K - n by omega, show K - n - 2 + 1 = K - n - 1 by omega] at h
        rw [r2 i, h, show K - (n+1) = K - n - 1 by omega, show K - n - 1 - 1 = K - n - 2 by omega]
        ring
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simpa using h1 i
  obtain ⟨r, r1, r2⟩ := all (K-1) (by omega)
  have hr := r1 i
  have kc : ((K-1 : ℕ):ℝ) + 1 = K := by
    have : K - 1 + 1 = K := by omega
    exact_mod_cast this
  rw [r2 i, show K - (K-1) = 1 by omega, show K - 1 + 1 = K by omega]
  have b1 := push_bound a a0 a1 _ E1 h1 K i
  have b0 := push_bound a a0 a1 _ E0 h0 (K-1) i
  rw [kc] at b0 hr
  rw [show ((K-1 : ℕ):ℝ) + 2 = K + 1 by linarith] at hr
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b1 b0)) hr)

end FluxWitnessP9
