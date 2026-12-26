import TransportError

/-! Taylor bounds with explicit constants, and periodic neighbours. -/

set_option autoImplicit false

namespace FluxWitnessP7
open Set heat_grid_bridge FluxWitnessP6

/-- A function that starts at 0 and does not decrease stays nonnegative. -/
theorem nonneg_of_deriv (φ φ' : ℝ → ℝ) (h : ℝ) (h0 : φ 0 = 0)
    (hd : ∀ s ∈ Icc 0 h, HasDerivAt φ (φ' s) s) (hp : ∀ s ∈ Icc 0 h, 0 ≤ φ' s) :
    ∀ s ∈ Icc 0 h, 0 ≤ φ s := by
  intro s hs
  have mono : MonotoneOn φ (Icc 0 h) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 h)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
    · exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · rw [(hd x (interior_subset hx)).deriv]
      exact hp x (interior_subset hx)
  have := mono ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  rwa [h0] at this

/-- First-order Taylor bound on `[a, a + h]`. -/
theorem taylor_one (g g1 g2 : ℝ → ℝ) (a h B : ℝ) (hh : 0 ≤ h)
    (d1 : ∀ s ∈ Icc a (a+h), HasDerivAt g (g1 s) s) (d2 : ∀ s ∈ Icc a (a+h), HasDerivAt g1 (g2 s) s)
    (hB : ∀ s ∈ Icc a (a+h), |g2 s| ≤ B) : |g (a+h) - g a - h * g1 a| ≤ B * h^2/2 := by
  have side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      0 ≤ B * h^2/2 - σ * (g (a+h) - g a - h * g1 a) := by
    have inside (s : ℝ) (hs : s ∈ Icc 0 h) : a + s ∈ Icc a (a+h) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have shift (s : ℝ) : HasDerivAt (fun s => a + s) 1 s := (hasDerivAt_id' s).const_add a
    have l1 (s : ℝ) (hs : s ∈ Icc 0 h) : 0 ≤ B * s - σ * (g1 (a+s) - g1 a) := by
      refine nonneg_of_deriv (fun s => B * s - σ * (g1 (a+s) - g1 a)) (fun s => B - σ * g2 (a+s)) h
        (by simp) (fun s hs => ?_) (fun s hs => ?_) s hs
      · have h1 := ((d2 _ (inside s hs)).comp s (shift s)).sub_const (g1 a)
        exact (((hasDerivAt_id' s).const_mul B).fun_sub (h1.const_mul σ)).congr_deriv (by ring)
      · have := abs_le.mp (hB _ (inside s hs))
        rcases hσ with e | e <;> subst e <;> linarith
    exact nonneg_of_deriv (fun s => B * s^2/2 - σ * (g (a+s) - g a - s * g1 a))
      (fun s => B * s - σ * (g1 (a+s) - g1 a)) h (by simp) (fun s hs => by
        have h1 := (((d1 _ (inside s hs)).comp s (shift s)).sub_const (g a)).fun_sub
          ((hasDerivAt_id' s).mul_const (g1 a))
        have h2 := ((hasDerivAt_pow 2 s).const_mul B).div_const 2
        exact (h2.fun_sub (h1.const_mul σ)).congr_deriv (by norm_num; ring)) l1 h ⟨hh, le_rfl⟩
  have p := side 1 (Or.inl rfl)
  have q := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- The same to the left. -/
theorem taylor_left (g g1 g2 : ℝ → ℝ) (x h B : ℝ) (hh : 0 ≤ h) (d1 : ∀ s, HasDerivAt g (g1 s) s)
    (d2 : ∀ s, HasDerivAt g1 (g2 s) s) (hB : ∀ s, |g2 s| ≤ B) :
    |g (x-h) - g x + h * g1 x| ≤ B * h^2/2 := by
  have flip (s : ℝ) : HasDerivAt (fun s => x - s) (-1) s := (hasDerivAt_id' s).const_sub x
  have t := taylor_one (fun s => g (x - s)) (fun s => -g1 (x - s)) (fun s => g2 (x - s)) 0 h B hh
    (fun s _ => ((d1 (x - s)).comp s (flip s)).congr_deriv (by ring))
    (fun s _ => (((d2 (x - s)).comp s (flip s)).fun_neg).congr_deriv (by ring)) (fun s _ => hB _)
  simp only [zero_add, sub_zero] at t
  rwa [show g (x-h) - g x - h * -g1 x = g (x-h) - g x + h * g1 x by ring] at t

/-- The second difference against the second derivative. -/
theorem taylor_second (g g1 g2 g3 g4 : ℝ → ℝ) (x h B : ℝ) (hh : 0 ≤ h)
    (d1 : ∀ s, HasDerivAt g (g1 s) s) (d2 : ∀ s, HasDerivAt g1 (g2 s) s)
    (d3 : ∀ s, HasDerivAt g2 (g3 s) s) (d4 : ∀ s, HasDerivAt g3 (g4 s) s) (hB : ∀ s, |g4 s| ≤ B) :
    |g (x+h) + g (x-h) - 2 * g x - h^2 * g2 x| ≤ B * h^4/12 := by
  have R (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (s : ℝ) :
      HasDerivAt (fun s => f (x+s)) (f' (x+s)) s :=
    ((hf (x+s)).comp s ((hasDerivAt_id' s).const_add x)).congr_deriv (by ring)
  have L (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (s : ℝ) :
      HasDerivAt (fun s => f (x-s)) (-f' (x-s)) s :=
    ((hf (x-s)).comp s ((hasDerivAt_id' s).const_sub x)).congr_deriv (by ring)
  have side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      0 ≤ B * h^4/12 - σ * (g (x+h) + g (x-h) - 2 * g x - h^2 * g2 x) := by
    have l3 (s : ℝ) (hs : s ∈ Icc 0 h) : 0 ≤ 2 * B * s - σ * (g3 (x+s) - g3 (x-s)) := by
      refine nonneg_of_deriv (fun s => 2 * B * s - σ * (g3 (x+s) - g3 (x-s)))
        (fun s => 2 * B - σ * (g4 (x+s) + g4 (x-s))) h (by simp) (fun s _ => ?_) (fun s _ => ?_) s hs
      · exact (((hasDerivAt_id' s).const_mul (2*B)).fun_sub
          (((R g3 g4 d4 s).fun_sub (L g3 g4 d4 s)).const_mul σ)).congr_deriv (by ring)
      · have p := abs_le.mp (hB (x+s))
        have q := abs_le.mp (hB (x-s))
        rcases hσ with e | e <;> subst e <;> linarith
    have l2 (s : ℝ) (hs : s ∈ Icc 0 h) :
        0 ≤ B * s^2 - σ * (g2 (x+s) + g2 (x-s) - 2 * g2 x) := by
      refine nonneg_of_deriv (fun s => B * s^2 - σ * (g2 (x+s) + g2 (x-s) - 2 * g2 x))
        (fun s => 2 * B * s - σ * (g3 (x+s) - g3 (x-s))) h (by simp; right; ring)
        (fun s _ => ?_) l3 s hs
      exact (((hasDerivAt_pow 2 s).const_mul B).fun_sub
        ((((R g2 g3 d3 s).fun_add (L g2 g3 d3 s)).sub_const (2 * g2 x)).const_mul σ)).congr_deriv
          (by norm_num; ring)
    have l1 (s : ℝ) (hs : s ∈ Icc 0 h) :
        0 ≤ B * s^3/3 - σ * (g1 (x+s) - g1 (x-s) - s * (2 * g2 x)) := by
      refine nonneg_of_deriv (fun s => B * s^3/3 - σ * (g1 (x+s) - g1 (x-s) - s * (2 * g2 x)))
        (fun s => B * s^2 - σ * (g2 (x+s) + g2 (x-s) - 2 * g2 x)) h (by simp)
        (fun s _ => ?_) l2 s hs
      exact ((((hasDerivAt_pow 3 s).const_mul B).div_const 3).fun_sub
        ((((R g1 g2 d2 s).fun_sub (L g1 g2 d2 s)).fun_sub
          ((hasDerivAt_id' s).mul_const (2 * g2 x))).const_mul σ)).congr_deriv (by norm_num; ring)
    exact nonneg_of_deriv
      (fun s => B * s^4/12 - σ * (g (x+s) + g (x-s) - 2 * g x - s^2 * g2 x))
      (fun s => B * s^3/3 - σ * (g1 (x+s) - g1 (x-s) - s * (2 * g2 x))) h (by simp; right; ring)
      (fun s _ => (((((hasDerivAt_pow 4 s).const_mul B).div_const 12).fun_sub
        ((((R g g1 d1 s).fun_add (L g g1 d1 s)).sub_const (2 * g x)).fun_sub
          ((hasDerivAt_pow 2 s).mul_const (g2 x)) |>.const_mul σ)).congr_deriv (by norm_num; ring)))
      l1 h ⟨hh, le_rfl⟩
  have p := side 1 (Or.inl rfl)
  have q := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- Right neighbour on the periodic grid. -/
def next {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The right neighbour of a periodic profile. -/
theorem next_value {n : Nat} (f : ℝ → ℝ) (L : ℝ) (per : ∀ x, f (x + L) = f x) (i : Fin n) :
    f (cell (L/n) (next i)) = f (cell (L/n) i + L/n) := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold cell next
  by_cases h : i.val + 1 = n
  · have e : (i.val + 1) % n = 0 := by rw [h, Nat.mod_self]
    simp only [e]
    have hi : (i.val:ℝ) = n - 1 := by
      have : ((i.val + 1 : Nat):ℝ) = n := by exact_mod_cast h
      push_cast at this
      linarith
    rw [← per]
    congr 1
    rw [hi]
    push_cast
    field_simp
    ring
  · have e : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [e]
    congr 1
    push_cast
    ring

theorem prev_value' {n : Nat} (f : ℝ → ℝ) (L : ℝ) (per : ∀ x, f (x + L) = f x) (i : Fin n) :
    f (cell (L/n) (prev i)) = f (cell (L/n) i - L/n) := by
  simpa using prev_value f L 0 per i

end FluxWitnessP7
