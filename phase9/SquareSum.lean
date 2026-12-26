import NearCore
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! A sum of squares behind the discrete wave equation.

Let `c² + s² = 1` and let `z` have the inverse `z'`. The sequence `U 0 = 1`, `U 1 = X`,
`U (k+2) = X * U (k+1) - U k` with `X = 2 c² + s² (z + z')` is, for every `k`, a sum of powers of `z` with
coefficients that are positive multiples of squares. So no coefficient is negative.

Idea: `X` is the trace of a commutator of a rotation and a diagonal 2 × 2 matrix, and `U k` is the trace of its
action on polynomials of degree `k` in two variables. The proof below only uses coefficients of polynomials. -/

set_option autoImplicit false

namespace FluxWitnessP9
open Polynomial Finset

/-! ### Traces of powers, for any 2 × 2 matrix -/

section Trace
variable {R : Type*} [CommRing R] (α β γ δ : R)

/-- Diagonal entry number `p` of the action of `(α β; γ δ)` on degree `p + q`. -/
noncomputable def diagEntry (p q : ℕ) : R := ((C α * X + C β)^p * (C γ * X + C δ)^q).coeff p

/-- The entry next to it. -/
noncomputable def nextEntry (p q : ℕ) : R := ((C α * X + C β)^p * (C γ * X + C δ)^q).coeff (p+1)

theorem coeff_linear_mul (a b : R) (P : R[X]) (n : ℕ) :
    ((C a * X + C b) * P).coeff (n+1) = a * P.coeff n + b * P.coeff (n+1) := by
  rw [add_mul, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_C_mul]

theorem coeff_linear_mul_zero (a b : R) (P : R[X]) :
    ((C a * X + C b) * P).coeff 0 = b * P.coeff 0 := by
  rw [mul_coeff_zero]
  simp

theorem diag_succ_left (p q : ℕ) : diagEntry α β γ δ (p+1) q =
    α * diagEntry α β γ δ p q + β * nextEntry α β γ δ p q := by
  unfold diagEntry nextEntry
  rw [pow_succ', mul_assoc, coeff_linear_mul]

theorem next_succ_right (p q : ℕ) : nextEntry α β γ δ p (q+1) =
    γ * diagEntry α β γ δ p q + δ * nextEntry α β γ δ p q := by
  unfold diagEntry nextEntry
  rw [show (C α * X + C β)^p * (C γ * X + C δ)^(q+1) =
    (C γ * X + C δ) * ((C α * X + C β)^p * (C γ * X + C δ)^q) by ring, coeff_linear_mul]

/-- The recurrence of the diagonal entries. `α δ - β γ` is the determinant. -/
theorem diag_rec (p q : ℕ) : diagEntry α β γ δ (p+1) (q+1) =
    α * diagEntry α β γ δ p (q+1) + δ * diagEntry α β γ δ (p+1) q -
      (α * δ - β * γ) * diagEntry α β γ δ p q := by
  rw [diag_succ_left, next_succ_right, diag_succ_left]
  ring

theorem diag_left (p : ℕ) : diagEntry α β γ δ (p+1) 0 = α * diagEntry α β γ δ p 0 := by
  rw [diag_succ_left]
  have : nextEntry α β γ δ p 0 = 0 := by
    unfold nextEntry
    rw [pow_zero, mul_one]
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt (natDegree_pow_le_of_le p natDegree_linear_le) (by omega)
  rw [this]
  ring

theorem diag_right (q : ℕ) : diagEntry α β γ δ 0 (q+1) = δ * diagEntry α β γ δ 0 q := by
  unfold diagEntry
  rw [pow_zero, one_mul, one_mul, pow_succ', coeff_linear_mul_zero]

/-- The trace on degree `k`. -/
noncomputable def powerTrace (k : ℕ) : R := ∑ x ∈ antidiagonal k, diagEntry α β γ δ x.1 x.2

theorem trace_zero : powerTrace α β γ δ 0 = 1 := by
  simp [powerTrace, diagEntry]

theorem trace_one : powerTrace α β γ δ 1 = α + δ := by
  have h0 : diagEntry α β γ δ 0 0 = 1 := by simp [diagEntry]
  unfold powerTrace
  rw [Nat.sum_antidiagonal_succ]
  simp only [Nat.antidiagonal_zero, sum_singleton]
  rw [diag_left, diag_right, h0]
  ring

/-- **The trace recurrence.** -/
theorem trace_rec (k : ℕ) : powerTrace α β γ δ (k+2) =
    (α + δ) * powerTrace α β γ δ (k+1) - (α * δ - β * γ) * powerTrace α β γ δ k := by
  have e2 : powerTrace α β γ δ (k+2) = diagEntry α β γ δ 0 (k+2) + diagEntry α β γ δ (k+2) 0 +
      ∑ x ∈ antidiagonal k, diagEntry α β γ δ (x.1+1) (x.2+1) := by
    unfold powerTrace
    rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
    ring
  have l1 : powerTrace α β γ δ (k+1) = diagEntry α β γ δ (k+1) 0 +
      ∑ x ∈ antidiagonal k, diagEntry α β γ δ x.1 (x.2+1) := by
    unfold powerTrace
    rw [Nat.sum_antidiagonal_succ']
  have r1 : powerTrace α β γ δ (k+1) = diagEntry α β γ δ 0 (k+1) +
      ∑ x ∈ antidiagonal k, diagEntry α β γ δ (x.1+1) x.2 := by
    unfold powerTrace
    rw [Nat.sum_antidiagonal_succ]
  rw [e2, add_mul]
  nth_rewrite 1 [l1]
  rw [r1, sum_congr rfl fun x _ => diag_rec α β γ δ x.1 x.2, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, diag_left α β γ δ (k+1), diag_right α β γ δ (k+1)]
  unfold powerTrace
  ring

end Trace

/-! ### The entries of a rotation -/

/-- `X^j` in `(c X + s)^p (-s X + c)^q`. -/
noncomputable def rot (c s : ℝ) (p q j : ℕ) : ℝ := ((C c * X + C s)^p * (C (-s) * X + C c)^q).coeff j

/-- The entries of the inverse rotation: `X^p` in `(c X - s)^j (s X + c)^l`. -/
noncomputable def rotInv (c s : ℝ) (j l p : ℕ) : ℝ :=
  ((C c * X + C (-s))^j * (C s * X + C c)^l).coeff p

theorem rot_zero (c s : ℝ) (q j l : ℕ) (h : j + l = q) :
    (j.factorial * l.factorial : ℝ) * rot c s 0 q j = q.factorial * rotInv c s j l 0 := by
  subst h
  unfold rot rotInv
  have e1 : ((C (-s) * X + C c)^(j+l) : ℝ[X]).coeff j = (-s)^j * c^l * ((j+l).choose j : ℝ) := by
    rw [add_pow, finsetSum_coeff]
    rw [sum_eq_single j]
    · rw [show ((C (-s) * X)^j * C c^(j+l-j) * ((j+l).choose j : ℝ[X]) : ℝ[X]) =
        C ((-s)^j * c^l * ((j+l).choose j : ℝ)) * X^j by
          rw [Nat.add_sub_cancel_left]
          simp only [map_mul, map_pow, map_natCast, mul_pow]
          ring, coeff_C_mul, coeff_X_pow_self, mul_one]
    · intro i _ hi
      rw [show ((C (-s) * X)^i * C c^(j+l-i) * ((j+l).choose i : ℝ[X]) : ℝ[X]) =
        C ((-s)^i * c^(j+l-i) * ((j+l).choose i : ℝ)) * X^i by
          simp only [map_mul, map_pow, map_natCast, mul_pow]
          ring, coeff_C_mul, coeff_X_pow, ite_eq_right (Ne.symm hi), mul_zero]
    · intro h
      exact absurd (mem_range.mpr (by omega)) h
  have e2 : ((C c * X + C (-s))^j * (C s * X + C c)^l : ℝ[X]).coeff 0 = (-s)^j * c^l := by
    rw [mul_coeff_zero, coeff_zero_eq_eval_zero, coeff_zero_eq_eval_zero]
    simp
  rw [pow_zero, one_mul, e1, e2]
  have h := Nat.add_choose_mul_factorial_mul_factorial j l
  have h' : ((j+l).choose j : ℝ) * j.factorial * l.factorial = (j+l).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast h
  rw [← h']
  ring

/-- Differentiating the inverse entries. -/
theorem rotInv_succ (c s : ℝ) (j l p : ℕ) : ((p:ℝ)+1) * rotInv c s j l (p+1) =
    j * c * rotInv c s (j-1) l p + l * s * rotInv c s j (l-1) p := by
  unfold rotInv
  have h := coeff_derivative ((C c * X + C (-s))^j * (C s * X + C c)^l : ℝ[X]) p
  have d : derivative ((C c * X + C (-s))^j * (C s * X + C c)^l : ℝ[X]) =
      C (j * c) * ((C c * X + C (-s))^(j-1) * (C s * X + C c)^l) +
        C (l * s) * ((C c * X + C (-s))^j * (C s * X + C c)^(l-1)) := by
    rw [derivative_mul, derivative_pow, derivative_pow]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, map_mul, map_natCast]
    ring
  rw [d, coeff_add, coeff_C_mul, coeff_C_mul] at h
  linarith

/-- **Symmetry.** The two sets of entries agree up to positive factors. -/
theorem rot_symm (c s : ℝ) (p : ℕ) : ∀ q j l : ℕ, j + l = p + q →
    (j.factorial * l.factorial : ℝ) * rot c s p q j =
      p.factorial * q.factorial * rotInv c s j l p := by
  induction p with
  | zero =>
    intro q j l h
    rw [rot_zero c s q j l (by omega)]
    simp
  | succ p ih =>
    intro q j l h
    have hd := rotInv_succ c s j l p
    have fp : ((p+1).factorial : ℝ) = (p+1) * p.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have goal : ((p+1).factorial : ℝ) * q.factorial * rotInv c s j l (p+1) =
        p.factorial * q.factorial *
          (j * c * rotInv c s (j-1) l p + l * s * rotInv c s j (l-1) p) := by
      rw [← hd, fp]
      ring
    rw [goal]
    have first : (j:ℝ) * c * (p.factorial * q.factorial * rotInv c s (j-1) l p) =
        if j = 0 then 0 else c * (j.factorial * l.factorial * rot c s p q (j-1)) := by
      rcases j with _ | j
      · simp
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel, ← ih q j l (by omega), Nat.factorial_succ]
        push_cast
        ring
    have second : (l:ℝ) * s * (p.factorial * q.factorial * rotInv c s j (l-1) p) =
        if l = 0 then 0 else s * (j.factorial * l.factorial * rot c s p q j) := by
      rcases l with _ | l
      · simp
      · rw [ite_eq_right (by omega), Nat.add_sub_cancel, ← ih q j l (by omega), Nat.factorial_succ]
        push_cast
        ring
    have top (h0 : l = 0) : rot c s p q j = 0 := by
      unfold rot
      apply coeff_eq_zero_of_natDegree_lt
      refine lt_of_le_of_lt (natDegree_mul_le_of_le
        (natDegree_pow_le_of_le p natDegree_linear_le)
        (natDegree_pow_le_of_le q natDegree_linear_le)) (by omega)
    have step : rot c s (p+1) q j = (if j = 0 then 0 else c * rot c s p q (j-1)) + s * rot c s p q j := by
      unfold rot
      rw [pow_succ', mul_assoc]
      rcases j with _ | j
      · rw [coeff_linear_mul_zero]
        simp
      · rw [coeff_linear_mul, ite_eq_right (by omega), Nat.add_sub_cancel]
    have split : (p.factorial * q.factorial : ℝ) *
        (j * c * rotInv c s (j-1) l p + l * s * rotInv c s j (l-1) p) =
        j * c * (p.factorial * q.factorial * rotInv c s (j-1) l p) +
          l * s * (p.factorial * q.factorial * rotInv c s j (l-1) p) := by ring
    rw [split, first, second, step]
    by_cases hj : j = 0 <;> by_cases hl : l = 0
    · omega
    · simp only [hj, hl, ite_true, ite_false]
      ring
    · rw [top hl]
      simp only [hj, hl, ite_true, ite_false]
      ring
    · simp only [hj, hl, ite_false]
      ring

/-- The weight of `z^j z'^p`: a positive multiple of a square. -/
noncomputable def weight (c s : ℝ) (p q j : ℕ) : ℝ := rot c s p q j * rotInv c s j (p+q-j) p

theorem weight_nonneg (c s : ℝ) (p q j : ℕ) (hj : j ≤ p + q) : 0 ≤ weight c s p q j := by
  unfold weight
  have h := rot_symm c s p q j (p+q-j) (by omega)
  have f1 : (0:ℝ) < p.factorial * q.factorial := by positivity
  have e : rotInv c s j (p+q-j) p =
      (j.factorial * (p+q-j).factorial : ℝ) / (p.factorial * q.factorial) * rot c s p q j := by
    field_simp
    linarith
  rw [e, show rot c s p q j * ((j.factorial * (p+q-j).factorial : ℝ) /
    (p.factorial * q.factorial) * rot c s p q j) = (j.factorial * (p+q-j).factorial : ℝ) /
    (p.factorial * q.factorial) * rot c s p q j ^ 2 by ring]
  positivity

/-! ### Putting the two together -/

section Expand
variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- Two linear forms in `u` and `v`, multiplied out. -/
theorem forms_expand {S : Type*} [CommRing S] [Algebra ℝ S] (a b : ℝ) (u v : S) (P : ℝ[X]) (n : ℕ)
    (hP : P.natDegree ≤ n) :
    ∑ j ∈ range (n+2), algebraMap ℝ S (((C a * X + C b) * P).coeff j) * (u^j * v^(n+1-j)) =
      (algebraMap ℝ S a * u + algebraMap ℝ S b * v) *
        ∑ j ∈ range (n+1), algebraMap ℝ S (P.coeff j) * (u^j * v^(n-j)) := by
  have top : P.coeff (n+1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have split (j : ℕ) : ((C a * X + C b) * P).coeff j =
      (if j = 0 then 0 else a * P.coeff (j-1)) + b * P.coeff j := by
    rcases j with _ | j
    · rw [coeff_linear_mul_zero]
      simp
    · rw [coeff_linear_mul, ite_eq_right (by omega), Nat.add_sub_cancel]
  rw [sum_congr rfl fun j _ => by rw [split j, map_add, add_mul], sum_add_distrib, add_mul]
  congr 1
  · rw [sum_range_succ']
    simp only [ite_true, map_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ite_false, Nat.add_sub_cancel, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [show n + 1 - (j+1) = n - j by omega, map_mul]
    ring
  · rw [sum_range_succ, top, mul_zero, map_zero, zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [show n + 1 - j = (n - j) + 1 by omega, map_mul]
    ring

theorem forms_power {S : Type*} [CommRing S] [Algebra ℝ S] (c s : ℝ) (u v : S) (p q : ℕ) :
    (algebraMap ℝ S c * u + algebraMap ℝ S s * v)^p *
      (algebraMap ℝ S (-s) * u + algebraMap ℝ S c * v)^q =
        ∑ j ∈ range (p+q+1), algebraMap ℝ S (rot c s p q j) * (u^j * v^(p+q-j)) := by
  have deg (p q : ℕ) : ((C c * X + C s)^p * (C (-s) * X + C c)^q : ℝ[X]).natDegree ≤ p + q := by
    refine (natDegree_mul_le_of_le (natDegree_pow_le_of_le p natDegree_linear_le)
      (natDegree_pow_le_of_le q natDegree_linear_le)).trans (by omega)
  induction p with
  | zero =>
    induction q with
    | zero => simp [rot]
    | succ q ih =>
      have h := forms_expand (-s) c u v _ (0+q) (deg 0 q)
      rw [pow_succ', mul_left_comm, ih]
      unfold rot at *
      rw [← h]
      refine sum_congr (by congr 1) fun j _ => ?_
      rw [show (C (-s) * X + C c) * ((C c * X + C s)^0 * (C (-s) * X + C c)^q) =
        ((C c * X + C s)^0 * (C (-s) * X + C c)^(q+1) : ℝ[X]) by ring]
      rfl
  | succ p ih =>
    have h := forms_expand c s u v _ (p+q) (deg p q)
    rw [pow_succ', mul_assoc, ih]
    unfold rot at *
    rw [← h]
    refine sum_congr (by congr 1; omega) fun j _ => ?_
    rw [show (C c * X + C s) * ((C c * X + C s)^p * (C (-s) * X + C c)^q) =
      ((C c * X + C s)^(p+1) * (C (-s) * X + C c)^q : ℝ[X]) by ring,
      show p + 1 + q - j = p + q + 1 - j by omega]

/-- One diagonal entry for the commutator, written with the weights. -/
theorem diag_weights (c s : ℝ) (z z' : R) (p q : ℕ) (hz : z * z' = 1) :
    diagEntry (algebraMap ℝ R (c^2) + algebraMap ℝ R (s^2) * z')
      (algebraMap ℝ R (c*s) * (z' - 1)) (algebraMap ℝ R (c*s) * (1 - z))
      (algebraMap ℝ R (s^2) * z + algebraMap ℝ R (c^2)) p q =
        ∑ j ∈ range (p+q+1), algebraMap ℝ R (weight c s p q j) * (z^j * z'^p) := by
  obtain ⟨u, hu⟩ : ∃ u : R[X], u = C z * (C (algebraMap ℝ R c) * X + C (algebraMap ℝ R (-s))) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : R[X], v = C (algebraMap ℝ R s) * X + C (algebraMap ℝ R c) := ⟨_, rfl⟩
  have am (r : ℝ) : algebraMap ℝ R[X] r = C (algebraMap ℝ R r) := rfl
  have zz : (C z * C z' : R[X]) = 1 := by rw [← C_mul, hz, C_1]
  have f1 : (C (algebraMap ℝ R (c^2) + algebraMap ℝ R (s^2) * z') * X +
      C (algebraMap ℝ R (c*s) * (z' - 1)) : R[X]) =
        C z' * (algebraMap ℝ R[X] c * u + algebraMap ℝ R[X] s * v) := by
    rw [hu, hv, am, am]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_one]
    linear_combination (-(C (algebraMap ℝ R c))^2 * X + C (algebraMap ℝ R c) * C (algebraMap ℝ R s)) * zz
  have f2 : (C (algebraMap ℝ R (c*s) * (1 - z)) * X +
      C (algebraMap ℝ R (s^2) * z + algebraMap ℝ R (c^2)) : R[X]) =
        algebraMap ℝ R[X] (-s) * u + algebraMap ℝ R[X] c * v := by
    rw [hu, hv, am, am]
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_one]
    ring
  have mono (j l : ℕ) : (u^j * v^l).coeff p = z^j * algebraMap ℝ R (rotInv c s j l p) := by
    have e : u^j * v^l = C (z^j) *
        ((C c * X + C (-s))^j * (C s * X + C c)^l : ℝ[X]).map (algebraMap ℝ R) := by
      rw [hu, hv]
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, map_C, map_X, mul_pow,
        map_pow]
      ring
    rw [e, coeff_C_mul, coeff_map]
    rfl
  unfold diagEntry
  rw [f1, f2, mul_pow, mul_assoc, forms_power, ← map_pow, coeff_C_mul, finsetSum_coeff, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [am, coeff_C_mul, mono]
  unfold weight
  rw [map_mul]
  ring

/-- The sequence `1, X, X² - 1, …`. For `X = 2 cos ψ` it is `sin((k+1)ψ) / sin ψ`. -/
def cheb (x : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | k+2 => x * cheb x (k+1) - cheb x k

/-- **The sum of squares.** -/
theorem cheb_weights (c s : ℝ) (h : c^2 + s^2 = 1) (z z' : R) (hz : z * z' = 1) (k : ℕ) :
    cheb (algebraMap ℝ R (2 * c^2) + algebraMap ℝ R (s^2) * (z + z')) k =
      ∑ x ∈ antidiagonal k, ∑ j ∈ range (k+1),
        algebraMap ℝ R (weight c s x.1 x.2 j) * (z^j * z'^x.1) := by
  obtain ⟨α, hα⟩ : ∃ α : R, α = algebraMap ℝ R (c^2) + algebraMap ℝ R (s^2) * z' := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : R, β = algebraMap ℝ R (c*s) * (z' - 1) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : R, γ = algebraMap ℝ R (c*s) * (1 - z) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : R, δ = algebraMap ℝ R (s^2) * z + algebraMap ℝ R (c^2) := ⟨_, rfl⟩
  have one : (algebraMap ℝ R c)^2 + (algebraMap ℝ R s)^2 = 1 := by
    rw [← map_pow, ← map_pow, ← map_add, h, map_one]
  have det : α * δ - β * γ = 1 := by
    rw [hα, hβ, hγ, hδ]
    simp only [map_mul, map_pow]
    linear_combination ((algebraMap ℝ R c)^2 + (algebraMap ℝ R s)^2 + 1) * one +
      (algebraMap ℝ R s)^2 * ((algebraMap ℝ R c)^2 + (algebraMap ℝ R s)^2) * hz
  have tr : algebraMap ℝ R (2 * c^2) + algebraMap ℝ R (s^2) * (z + z') = α + δ := by
    rw [hα, hδ]
    simp only [map_mul, map_pow, map_ofNat]
    ring
  have key : ∀ k, cheb (α + δ) k = powerTrace α β γ δ k ∧
      cheb (α + δ) (k+1) = powerTrace α β γ δ (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨(trace_zero _ _ _ _).symm, (trace_one _ _ _ _).symm⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [trace_rec, det, one_mul, ← ih.1, ← ih.2]
      rfl
  rw [tr, (key k).1]
  unfold powerTrace
  refine sum_congr rfl fun x hx => ?_
  rw [hα, hβ, hγ, hδ, diag_weights c s z z' x.1 x.2 hz, mem_antidiagonal.mp hx]

end Expand

/-- At `z = 1` all weights together give `k + 1`. -/
theorem weights_total (c s : ℝ) (h : c^2 + s^2 = 1) (k : ℕ) :
    ∑ x ∈ antidiagonal k, ∑ j ∈ range (k+1), weight c s x.1 x.2 j = (k:ℝ) + 1 := by
  have e := cheb_weights (R := ℝ) c s h 1 1 (by norm_num) k
  simp only [one_pow, mul_one, Algebra.algebraMap_self, RingHom.id_apply] at e
  rw [← e, show 2 * c^2 + s^2 * (1+1) = (2:ℝ) by linarith]
  have key : ∀ k : ℕ, cheb (2:ℝ) k = (k:ℝ) + 1 ∧ cheb (2:ℝ) (k+1) = ((k:ℝ) + 1) + 1 := by
    intro k
    induction k with
    | zero => norm_num [cheb]
    | succ k ih =>
      refine ⟨by rw [ih.2]; push_cast; ring, ?_⟩
      show 2 * cheb (2:ℝ) (k+1) - cheb (2:ℝ) k = _
      rw [ih.1, ih.2]
      push_cast
      ring
  exact (key k).1

end FluxWitnessP9
