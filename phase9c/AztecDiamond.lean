import PlaneKernel
import Mathlib.Algebra.Polynomial.Reverse

/-! The two-dimensional response at the largest timestep is known from another field. It is the creation rate of biased random domino tilings of
the Aztec diamond: Cohn, Elkies and Propp, Proposition 23, and Boutillier, Bouttier, Chapuy, Corteel and Ramassamy, Proposition 21. There it is
a probability. This file proves that the two formulas give the same numbers. It says nothing about tilings: that the formula is a probability is
taken from the literature. -/
namespace FluxWitnessP9c
open FluxWitnessP9 FluxWitnessP9b Polynomial

/-- The coefficient in their formula: `z ^ A` in `(1 - z)^B (1 + z/l)^(n-B)`. -/
noncomputable def aztec (l : ℝ) (A B n : ℕ) : ℝ := ((C (-1) * X + C 1)^B * (C (1/l) * X + C 1)^(n-B)).coeff A

theorem reflect_linear (a b : ℝ) : ∀ n : ℕ, reflect n ((C a * X + C b)^n) = (C b * X + C a)^n
  | 0 => by simp
  | n+1 => by
    have d : (C a * X + C b : ℝ[X]).natDegree ≤ 1 := natDegree_linear_le
    have one : reflect 1 (C a * X + C b : ℝ[X]) = C b * X + C a := by
      rw [reflect_add, reflect_C_mul, reflect_C]
      have : reflect 1 (X : ℝ[X]) = 1 := by simpa using reflect_C_mul_X_pow (R := ℝ) 1 1 (c := 1)
      rw [this]; simp; ring
    rw [pow_succ, reflect_mul _ _ (natDegree_pow_le_of_le n d |>.trans (by omega)) d, reflect_linear a b n, one, pow_succ]

theorem rot_reverse (c s : ℝ) (p q j : ℕ) (hj : j ≤ p + q) : rot c s p q j = ((C s * X + C c)^p * (C c * X + C (-s))^q).coeff (p+q-j) := by
  have d (a b : ℝ) (n : ℕ) : ((C a * X + C b)^n : ℝ[X]).natDegree ≤ n := natDegree_pow_le_of_le n natDegree_linear_le |>.trans (by omega)
  rw [rot, ← reflect_linear c s p, ← reflect_linear (-s) c q, ← reflect_mul _ _ (d _ _ _) (d _ _ _), coeff_reflect,
    revAt_le (by omega), Nat.sub_sub_self hj]

/-- Pulling the factors out of a product of two linear powers. -/
theorem scaled (c s : ℝ) (c0 : c ≠ 0) (s0 : s ≠ 0) (m n A : ℕ) : ((C s * X + C c)^m * (C c * X + C (-s))^n).coeff A =
    c^m * (-s)^n * (-(s/c))^A * ((C (-1) * X + C 1)^m * (C (1/(s^2/c^2)) * X + C 1)^n).coeff A := by
  have e : ((C s * X + C c)^m * (C c * X + C (-s))^n : ℝ[X]) =
      C (c^m * (-s)^n) * ((C (-1) * X + C 1)^m * (C (1/(s^2/c^2)) * X + C 1)^n).comp (C (-(s/c)) * X) := by
    have h1 : (C s * X + C c : ℝ[X]) = C c * (C (-1) * (C (-(s/c)) * X) + C 1) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul]; congr 3 <;> field_simp
    have h2 : (C c * X + C (-s) : ℝ[X]) = C (-s) * (C (1/(s^2/c^2)) * (C (-(s/c)) * X) + C 1) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← C_mul]; congr 3 <;> field_simp
    rw [h1, h2, mul_pow, mul_pow, mul_comp, pow_comp, pow_comp, C_mul, C_pow, C_pow]
    simp only [add_comp, mul_comp, C_comp, X_comp]
    ring
  rw [e, coeff_C_mul, comp_C_mul_X_coeff]
  ring

/-- **The bridge.** With `a = 1/(1+l)` and `b = l/(1+l)`, the response after `n = p + q` steps at the point `(x, y) = (q - j, j - p)` is the
creation rate `Cr(x, y, n+1) = (l/(1+l))^n c(A, B) c(B, A)` with `A = (n - x - y)/2 = p` and `B = (n + x - y)/2 = p + q - j`. -/
theorem creation_rate (l : ℝ) (l0 : 0 < l) (p q j : ℕ) (hj : j ≤ p + q) :
    planePush (1/(1+l)) (l/(1+l)) (p+q) ((q:ℤ) - j) ((j:ℤ) - p) =
      (l/(1+l))^(p+q) * aztec l p (p+q-j) (p+q) * aztec l (p+q-j) p (p+q) := by
  have hl : 0 < 1 + l := by linarith
  set c := √(1/(1+l)) with hc
  set s := √(l/(1+l)) with hs
  have c0 : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have s0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have c2 : c^2 = 1/(1+l) := Real.sq_sqrt (by positivity)
  have s2 : s^2 = l/(1+l) := Real.sq_sqrt (by positivity)
  have r : s^2/c^2 = l := by rw [c2, s2]; field_simp
  rw [planePush_square _ _ c s c2 s2 (by field_simp) p q j hj]
  have sym := rot_symm c s p q j (p+q-j) (by omega)
  have f1 : (0:ℝ) < p.factorial * q.factorial := by positivity
  have e1 : (j.factorial * (p+q-j).factorial : ℝ) / (p.factorial * q.factorial) * rot c s p q j ^ 2 =
      rot c s p q j * rotInv c s j (p+q-j) p := by
    field_simp; linear_combination (rot c s p q j) * sym
  have e2 := rot_reverse c s p q j hj
  rw [scaled c s c0.ne' s0.ne', r] at e2
  have e3 : rotInv c s j (p+q-j) p = ((C s * X + C c)^(p+q-j) * (C c * X + C (-s))^j).coeff p := by rw [rotInv, mul_comm]
  rw [scaled c s c0.ne' s0.ne', r] at e3
  have a1 : aztec l p (p+q-j) (p+q) = ((C (-1) * X + C 1)^(p+q-j) * (C (1/l) * X + C 1)^j).coeff p := by
    rw [aztec, Nat.sub_sub_self hj]
  have a2 : aztec l (p+q-j) p (p+q) = ((C (-1) * X + C 1)^p * (C (1/l) * X + C 1)^q).coeff (p+q-j) := by
    rw [aztec, Nat.add_sub_cancel_left]
  rw [e1, e2, e3, ← a1, ← a2, ← s2]
  obtain ⟨m, hm⟩ : ∃ m, p + q = j + m := ⟨p+q-j, by omega⟩
  rw [show p + q - j = m by omega]
  have w : c^p * (-s)^q * (-(s/c))^m * (c^m * (-s)^j * (-(s/c))^p) = (s^2)^(p+q) := by
    have t (n : ℕ) : c^n * (-(s/c))^n = (-s)^n := by rw [← mul_pow]; congr 1; field_simp
    calc _ = (c^p * (-(s/c))^p) * (c^m * (-(s/c))^m) * (-s)^q * (-s)^j := by ring
      _ = (-s)^((p+q) + (j+m)) := by rw [t, t]; ring
      _ = _ := by rw [← hm, ← two_mul, pow_mul, neg_sq]
  linear_combination (aztec l p m (p+q) * aztec l m p (p+q)) * w
end FluxWitnessP9c
