import Leapfrog
import TransportRounding

/-! The five-point scheme for the wave equation in two dimensions, at its largest stable timestep.

With `a = (c₁ dt / h₁)²` and `b = (c₂ dt / h₂)²` the scheme is stable for `a + b ≤ 1`. At `a + b = 1` the middle value
drops out, and one step is `u (k+2) = a (left + right) + b (down + up) - u k`.

There the response to one push is never negative. Every value of it is a single square times a positive number.
Just below the largest timestep this is false (`FrontValues.lean`), and from three dimensions on it is false
at the largest timestep (`Dimension.lean`). -/

set_option autoImplicit false

namespace FluxWitnessP9b
open Finset FluxWitnessP9

section Shifts
variable {ι : Type*}

/-- The two-dimensional step at the largest timestep. `σ` and `τ` are the shifts in the two directions. -/
def cross (a b : ℝ) (σ τ : Equiv.Perm ι) : Module.End ℝ (ι → ℝ) where
  toFun v := fun i => a * (v (σ i) + v (σ⁻¹ i)) + b * (v (τ i) + v (τ⁻¹ i))
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' r v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Move by `m` places in one direction and `n` in the other. -/
def moveBy (σ τ : Equiv.Perm ι) (x : ℤ × ℤ) : Module.End ℝ (ι → ℝ) where
  toFun v := fun i => v ((σ ^ x.1 * τ ^ x.2) i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem moveBy_add (σ τ : Equiv.Perm ι) (h : Commute σ τ) (x y : ℤ × ℤ) :
    moveBy σ τ (x + y) = moveBy σ τ x * moveBy σ τ y := by
  apply LinearMap.ext
  intro v
  funext i
  show v ((σ ^ (x.1 + y.1) * τ ^ (x.2 + y.2)) i) = v ((σ ^ y.1 * τ ^ y.2) ((σ ^ x.1 * τ ^ x.2) i))
  rw [← Equiv.Perm.mul_apply]
  congr 2
  have e1 : σ ^ x.1 * σ ^ y.1 = σ ^ y.1 * σ ^ x.1 := by rw [← zpow_add, ← zpow_add, add_comm]
  have e2 : τ ^ x.2 * τ ^ y.2 = τ ^ y.2 * τ ^ x.2 := by rw [← zpow_add, ← zpow_add, add_comm]
  have e3 : σ ^ x.1 * τ ^ y.2 = τ ^ y.2 * σ ^ x.1 := (h.zpow_zpow x.1 y.2).eq
  rw [zpow_add, zpow_add, e1, e2]
  calc σ ^ y.1 * σ ^ x.1 * (τ ^ y.2 * τ ^ x.2) = σ ^ y.1 * (σ ^ x.1 * τ ^ y.2) * τ ^ x.2 := by
        simp only [mul_assoc]
    _ = σ ^ y.1 * τ ^ y.2 * (σ ^ x.1 * τ ^ x.2) := by rw [e3]; simp only [mul_assoc]

/-- Laurent polynomials in two variables act on functions. -/
noncomputable def act2 (σ τ : Equiv.Perm ι) (h : Commute σ τ) :
    AddMonoidAlgebra ℝ (ℤ × ℤ) →ₐ[ℝ] Module.End ℝ (ι → ℝ) :=
  AddMonoidAlgebra.lift ℝ (Module.End ℝ (ι → ℝ)) (ℤ × ℤ)
    { toFun := fun x => moveBy σ τ x.toAdd
      map_one' := by
        apply LinearMap.ext
        intro v
        funext i
        simp [moveBy]
      map_mul' := fun x y => moveBy_add σ τ h x.toAdd y.toAdd }

/-- One monomial. -/
noncomputable def mon (x : ℤ × ℤ) : AddMonoidAlgebra ℝ (ℤ × ℤ) := AddMonoidAlgebra.single x 1

theorem mon_mul (x y : ℤ × ℤ) : mon x * mon y = mon (x + y) := by
  simp [mon, AddMonoidAlgebra.single_mul_single]

theorem mon_zero : mon 0 = 1 := rfl

theorem mon_pow (x : ℤ × ℤ) (n : ℕ) : mon x ^ n = mon (n • x) := by
  simp [mon, AddMonoidAlgebra.single_pow]

theorem act2_mon (σ τ : Equiv.Perm ι) (h : Commute σ τ) (x : ℤ × ℤ) : act2 σ τ h (mon x) = moveBy σ τ x := by
  unfold act2 mon
  rw [AddMonoidAlgebra.lift_single]
  simp

theorem respond_act (a b c s : ℝ) (hc : c^2 = a) (hs : s^2 = b) (σ τ : Equiv.Perm ι) (h : Commute σ τ)
    (k : ℕ) : respond (cross a b σ τ) k = act2 σ τ h (cheb (algebraMap ℝ _ (c^2) * (mon (1,0) + mon (-1,0)) +
      algebraMap ℝ _ (s^2) * (mon (0,1) + mon (0,-1))) k) := by
  have base : act2 σ τ h (algebraMap ℝ _ (c^2) * (mon (1,0) + mon (-1,0)) +
      algebraMap ℝ _ (s^2) * (mon (0,1) + mon (0,-1))) = cross a b σ τ := by
    rw [map_add, map_mul, map_mul, map_add, map_add, act2_mon, act2_mon, act2_mon, act2_mon,
      AlgHom.commutes, AlgHom.commutes, hc, hs]
    apply LinearMap.ext
    intro v
    funext i
    simp [cross, moveBy, Module.algebraMap_end_apply]
    ring
  have key : ∀ k, respond (cross a b σ τ) k = act2 σ τ h (cheb (algebraMap ℝ _ (c^2) *
        (mon (1,0) + mon (-1,0)) + algebraMap ℝ _ (s^2) * (mon (0,1) + mon (0,-1))) k) ∧
      respond (cross a b σ τ) (k+1) = act2 σ τ h (cheb (algebraMap ℝ _ (c^2) *
        (mon (1,0) + mon (-1,0)) + algebraMap ℝ _ (s^2) * (mon (0,1) + mon (0,-1))) (k+1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp only [respond, cheb, map_one]
      · simp only [respond, cheb]
        exact base.symm
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      simp only [respond, cheb]
      rw [map_sub, map_mul, base, ← ih.1, ← ih.2]
  exact (key k).1

/-- **The response with explicit weights**, all of them positive multiples of squares. -/
theorem respond_weights (a b c s : ℝ) (hc : c^2 = a) (hs : s^2 = b) (hab : a + b = 1)
    (σ τ : Equiv.Perm ι) (h : Commute σ τ) (k : ℕ) (v : ι → ℝ) (i : ι) :
    respond (cross a b σ τ) k v i = ∑ x ∈ antidiagonal k, ∑ j ∈ range (k+1), weight c s x.1 x.2 j *
      v ((σ ^ ((j:ℤ) - x.2) * τ ^ ((x.1:ℤ) - j)) i) := by
  have u1 : mon (1,0) * mon (-1,0) = 1 := by
    rw [mon_mul, ← mon_zero]
    rfl
  have u2 : mon (0,1) * mon (0,-1) = 1 := by
    rw [mon_mul, ← mon_zero]
    rfl
  rw [respond_act a b c s hc hs σ τ h, cheb_two c s (by rw [hc, hs, hab]) _ _ _ _ u1 u2, map_sum,
    LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  have e : mon (1,0) ^ j * mon (-1,0) ^ x.2 * mon (0,1) ^ x.1 * mon (0,-1) ^ j =
      mon ((j:ℤ) - x.2, (x.1:ℤ) - j) := by
    rw [mon_pow, mon_pow, mon_pow, mon_pow, mon_mul, mon_mul, mon_mul]
    congr 1
    ext <;> simp <;> ring
  rw [e, map_mul, act2_mon, AlgHom.commutes]
  simp only [Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- **The two-dimensional scheme is tame at its largest timestep.** -/
theorem cross_tame (a b : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hab : a + b = 1) (σ τ : Equiv.Perm ι)
    (h : Commute σ τ) : Tame (cross a b σ τ) := by
  intro k v B hv i
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt b := ⟨_, rfl⟩
  have hc' : c^2 = a := by rw [hc, Real.sq_sqrt a0]
  have hs' : s^2 = b := by rw [hs, Real.sq_sqrt b0]
  rw [respond_weights a b c s hc' hs' hab σ τ h, ← weights_total c s (by rw [hc', hs', hab]) k, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hx' := mem_antidiagonal.mp hx
  have hj' := mem_range.mp hj
  rw [abs_mul, abs_of_nonneg (weight_nonneg c s x.1 x.2 j (by omega))]
  exact mul_le_mul_of_nonneg_left (hv _) (weight_nonneg c s x.1 x.2 j (by omega))
end Shifts

/-! ### The response on the infinite grid -/

/-- One push at the origin, followed by the five-point scheme with any `a` and `b`. `planePush a b k` holds the
values `k` steps after the push. -/
def planePush (a b : ℝ) : ℕ → ℤ → ℤ → ℝ
  | 0 => fun m n => if m = 0 ∧ n = 0 then 1 else 0
  | 1 => fun m n => 2 * (1 - a - b) * (if m = 0 ∧ n = 0 then 1 else 0) +
      a * ((if m + 1 = 0 ∧ n = 0 then 1 else 0) + (if m - 1 = 0 ∧ n = 0 then 1 else 0)) +
      b * ((if m = 0 ∧ n + 1 = 0 then 1 else 0) + (if m = 0 ∧ n - 1 = 0 then 1 else 0))
  | k+2 => fun m n => 2 * (1 - a - b) * planePush a b (k+1) m n +
      a * (planePush a b (k+1) (m+1) n + planePush a b (k+1) (m-1) n) +
      b * (planePush a b (k+1) m (n+1) + planePush a b (k+1) m (n-1)) - planePush a b k m n

/-- Shifts of the grid. -/
def right : Equiv.Perm (ℤ × ℤ) :=
  ⟨fun x => (x.1 + 1, x.2), fun x => (x.1 - 1, x.2), fun x => by simp, fun x => by simp⟩
def up : Equiv.Perm (ℤ × ℤ) :=
  ⟨fun x => (x.1, x.2 + 1), fun x => (x.1, x.2 - 1), fun x => by simp, fun x => by simp⟩

theorem right_up : Commute right up := Equiv.ext fun _ => rfl

theorem right_zpow (n : ℤ) (x : ℤ × ℤ) : (right ^ n) x = (x.1 + n, x.2) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp only [right, Equiv.coe_fn_mk]
    ext <;> simp
    ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have : right⁻¹ x = (x.1 - 1, x.2) := rfl
    rw [this]
    ext <;> simp
    ring

theorem up_zpow (n : ℤ) (x : ℤ × ℤ) : (up ^ n) x = (x.1, x.2 + n) := by
  induction n using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp only [up, Equiv.coe_fn_mk]
    ext <;> simp
    ring
  | pred n ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    have : up⁻¹ x = (x.1, x.2 - 1) := rfl
    rw [this]
    ext <;> simp
    ring

/-- The unit push. -/
def unitPush (x : ℤ × ℤ) : ℝ := if x.1 = 0 ∧ x.2 = 0 then 1 else 0

theorem planePush_respond (a b : ℝ) (hab : a + b = 1) (k : ℕ) (m n : ℤ) :
    planePush a b k m n = respond (cross a b right up) k unitPush (m, n) := by
  have z : 1 - a - b = 0 := by linarith
  have key : ∀ k, (∀ m n, planePush a b k m n = respond (cross a b right up) k unitPush (m, n)) ∧
      ∀ m n, planePush a b (k+1) m n = respond (cross a b right up) (k+1) unitPush (m, n) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun m n => rfl, fun m n => ?_⟩
      show planePush a b 1 m n = cross a b right up unitPush (m, n)
      simp only [planePush, z, mul_zero, zero_mul, zero_add]
      rfl
    | succ k ih =>
      refine ⟨ih.2, fun m n => ?_⟩
      show 2 * (1 - a - b) * planePush a b (k+1) m n +
        a * (planePush a b (k+1) (m+1) n + planePush a b (k+1) (m-1) n) +
        b * (planePush a b (k+1) m (n+1) + planePush a b (k+1) m (n-1)) - planePush a b k m n = _
      rw [ih.1, ih.2, ih.2, ih.2, ih.2, ih.2, z]
      show _ = cross a b right up (respond (cross a b right up) (k+1) unitPush) (m, n) -
        respond (cross a b right up) k unitPush (m, n)
      show _ = a * (respond (cross a b right up) (k+1) unitPush (m+1, n) +
        respond (cross a b right up) (k+1) unitPush (m-1, n)) +
        b * (respond (cross a b right up) (k+1) unitPush (m, n+1) +
          respond (cross a b right up) (k+1) unitPush (m, n-1)) -
        respond (cross a b right up) k unitPush (m, n)
      ring
  exact (key k).1 m n

/-- **Every value is one square times a positive number.** After `p + q` steps the value at the point
`(q - j, j - p)` is `rot² · j! l! / (p! q!)` with `l = p + q - j`. `rot` is an entry of a rotation. -/
theorem planePush_square (a b c s : ℝ) (hc : c^2 = a) (hs : s^2 = b) (hab : a + b = 1) (p q j : ℕ)
    (hj : j ≤ p + q) : planePush a b (p+q) ((q:ℤ) - j) ((j:ℤ) - p) =
      (j.factorial * (p+q-j).factorial : ℝ) / (p.factorial * q.factorial) * rot c s p q j ^ 2 := by
  have w : weight c s p q j =
      (j.factorial * (p+q-j).factorial : ℝ) / (p.factorial * q.factorial) * rot c s p q j ^ 2 := by
    unfold weight
    have h := rot_symm c s p q j (p+q-j) (by omega)
    have f1 : (0:ℝ) < p.factorial * q.factorial := by positivity
    have e : rotInv c s j (p+q-j) p =
        (j.factorial * (p+q-j).factorial : ℝ) / (p.factorial * q.factorial) * rot c s p q j := by
      field_simp
      linarith
    rw [e]
    ring
  have hit (x y : ℕ) (i : ℕ) : unitPush ((right ^ ((i:ℤ) - y) * up ^ ((x:ℤ) - i)) ((q:ℤ) - j, (j:ℤ) - p)) =
      if (q:ℤ) - j + (i - y) = 0 ∧ (j:ℤ) - p + (x - i) = 0 then 1 else 0 := by
    rw [Equiv.Perm.mul_apply, up_zpow, right_zpow]
    rfl
  rw [planePush_respond a b hab, respond_weights a b c s hc hs hab right up right_up, ← w]
  rw [sum_eq_single (p, q)]
  · rw [sum_eq_single j]
    · rw [hit, ite_eq_left (by constructor <;> ring), mul_one]
    · intro i _ hi
      rw [hit, ite_eq_right (by omega), mul_zero]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  · intro x hx hne
    refine sum_eq_zero fun i _ => ?_
    have hx' := mem_antidiagonal.mp hx
    have : x.1 ≠ p := fun e => hne (Prod.ext e (by simp only; omega))
    rw [hit, ite_eq_right (by omega), mul_zero]
  · intro h
    exact absurd (show (p, q) ∈ antidiagonal (p+q) from mem_antidiagonal.mpr rfl) h

/-- **No negative value**, at the largest timestep, at any point and after any number of steps. -/
theorem planePush_nonneg (a b : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hab : a + b = 1) (k : ℕ) (m n : ℤ) :
    0 ≤ planePush a b k m n := by
  obtain ⟨c, hc⟩ : ∃ c, c = Real.sqrt a := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt b := ⟨_, rfl⟩
  have hc' : c^2 = a := by rw [hc, Real.sq_sqrt a0]
  have hs' : s^2 = b := by rw [hs, Real.sq_sqrt b0]
  rw [planePush_respond a b hab, respond_weights a b c s hc' hs' hab right up right_up]
  refine sum_nonneg fun x hx => sum_nonneg fun j hj => ?_
  have hx' := mem_antidiagonal.mp hx
  have hj' := mem_range.mp hj
  refine mul_nonneg (weight_nonneg c s x.1 x.2 j (by omega)) ?_
  unfold unitPush
  split_ifs <;> norm_num

/-! ### The timestep and the dimension cannot be changed -/

/-- The value at the origin two steps after the push. -/
theorem planePush_two (a b : ℝ) : planePush a b 2 0 0 = 4 * (1 - a - b)^2 + 2 * a^2 + 2 * b^2 - 1 := by
  simp only [planePush]
  norm_num
  ring

/-- At the largest timestep this value is `(a - b)²`. -/
theorem planePush_two_limit (a b : ℝ) (hab : a + b = 1) : planePush a b 2 0 0 = (a - b)^2 := by
  rw [planePush_two, show b = 1 - a by linarith]
  ring

/-- **Below the largest timestep there are negative values.** Here for equal `a = b` between 3/10 and 1/2. -/
theorem planePush_negative (a : ℝ) (h0 : 3/10 < a) (h1 : a < 1/2) : planePush a a 2 0 0 < 0 := by
  rw [planePush_two]
  nlinarith [mul_pos (sub_pos.mpr h0) (sub_pos.mpr h1)]

/-- The seven-point scheme in three dimensions, after one push at the origin. -/
def spacePush (a : ℝ) : ℕ → ℤ → ℤ → ℤ → ℝ
  | 0 => fun l m n => if l = 0 ∧ m = 0 ∧ n = 0 then 1 else 0
  | 1 => fun l m n => 2 * (1 - 3 * a) * (if l = 0 ∧ m = 0 ∧ n = 0 then 1 else 0) +
      a * ((if l + 1 = 0 ∧ m = 0 ∧ n = 0 then 1 else 0) + (if l - 1 = 0 ∧ m = 0 ∧ n = 0 then 1 else 0) +
        (if l = 0 ∧ m + 1 = 0 ∧ n = 0 then 1 else 0) + (if l = 0 ∧ m - 1 = 0 ∧ n = 0 then 1 else 0) +
        (if l = 0 ∧ m = 0 ∧ n + 1 = 0 then 1 else 0) + (if l = 0 ∧ m = 0 ∧ n - 1 = 0 then 1 else 0))
  | k+2 => fun l m n => 2 * (1 - 3 * a) * spacePush a (k+1) l m n +
      a * (spacePush a (k+1) (l+1) m n + spacePush a (k+1) (l-1) m n +
        spacePush a (k+1) l (m+1) n + spacePush a (k+1) l (m-1) n +
        spacePush a (k+1) l m (n+1) + spacePush a (k+1) l m (n-1)) - spacePush a k l m n

/-- **In three dimensions the property is lost**, also at the largest timestep `a = 1/3`. -/
theorem spacePush_negative : spacePush (1/3) 2 0 0 0 = -1/3 := by
  simp only [spacePush]
  norm_num

end FluxWitnessP9b
