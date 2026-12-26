import WaveExact

/-! The exact solution of the wave equation, put into one step of the scheme. -/

set_option autoImplicit false

namespace FluxWitnessP9
open Set FluxWitnessP7

theorem chain (f : ℝ → ℝ) (n k : ℕ) (hf : ContDiff ℝ n f) (hk : k < n) (y : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f y) y := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k (by exact_mod_cast hk) y).hasDerivAt

/-- Taylor to third order on one side, with a bound from the fourth derivative. -/
theorem taylor_four (g g1 g2 g3 g4 : ℝ → ℝ) (x h B : ℝ) (hh : 0 ≤ h)
    (d1 : ∀ s, HasDerivAt g (g1 s) s) (d2 : ∀ s, HasDerivAt g1 (g2 s) s)
    (d3 : ∀ s, HasDerivAt g2 (g3 s) s) (d4 : ∀ s, HasDerivAt g3 (g4 s) s) (hB : ∀ s, |g4 s| ≤ B) :
    |g (x+h) - g x - h * g1 x - h^2/2 * g2 x - h^3/6 * g3 x| ≤ B * h^4/24 := by
  have R (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (s : ℝ) :
      HasDerivAt (fun s => f (x+s)) (f' (x+s)) s :=
    ((hf (x+s)).comp s ((hasDerivAt_id' s).const_add x)).congr_deriv (by ring)
  have side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : 0 ≤ B * h^4/24 -
      σ * (g (x+h) - g x - h * g1 x - h^2/2 * g2 x - h^3/6 * g3 x) := by
    have l3 (s : ℝ) (hs : s ∈ Icc 0 h) : 0 ≤ B * s - σ * (g3 (x+s) - g3 x) := by
      refine nonneg_of_deriv (fun s => B * s - σ * (g3 (x+s) - g3 x)) (fun s => B - σ * g4 (x+s)) h
        (by simp) (fun s _ => ?_) (fun s _ => ?_) s hs
      · exact (((hasDerivAt_id' s).const_mul B).fun_sub
          (((R g3 g4 d4 s).sub_const (g3 x)).const_mul σ)).congr_deriv (by ring)
      · have p := abs_le.mp (hB (x+s))
        rcases hσ with e | e <;> subst e <;> linarith
    have l2 (s : ℝ) (hs : s ∈ Icc 0 h) :
        0 ≤ B * s^2/2 - σ * (g2 (x+s) - g2 x - s * g3 x) := by
      refine nonneg_of_deriv (fun s => B * s^2/2 - σ * (g2 (x+s) - g2 x - s * g3 x))
        (fun s => B * s - σ * (g3 (x+s) - g3 x)) h (by simp) (fun s _ => ?_) l3 s hs
      exact ((((hasDerivAt_pow 2 s).const_mul B).div_const 2).fun_sub
        ((((R g2 g3 d3 s).sub_const (g2 x)).fun_sub
          ((hasDerivAt_id' s).mul_const (g3 x))).const_mul σ)).congr_deriv (by norm_num; ring)
    have l1 (s : ℝ) (hs : s ∈ Icc 0 h) :
        0 ≤ B * s^3/6 - σ * (g1 (x+s) - g1 x - s * g2 x - s^2/2 * g3 x) := by
      refine nonneg_of_deriv (fun s => B * s^3/6 - σ * (g1 (x+s) - g1 x - s * g2 x - s^2/2 * g3 x))
        (fun s => B * s^2/2 - σ * (g2 (x+s) - g2 x - s * g3 x)) h (by simp) (fun s _ => ?_) l2 s hs
      exact ((((hasDerivAt_pow 3 s).const_mul B).div_const 6).fun_sub
        (((((R g1 g2 d2 s).sub_const (g1 x)).fun_sub ((hasDerivAt_id' s).mul_const (g2 x))).fun_sub
          (((hasDerivAt_pow 2 s).div_const 2).mul_const (g3 x))).const_mul σ)).congr_deriv
            (by norm_num; ring)
    refine nonneg_of_deriv
      (fun s => B * s^4/24 - σ * (g (x+s) - g x - s * g1 x - s^2/2 * g2 x - s^3/6 * g3 x))
      (fun s => B * s^3/6 - σ * (g1 (x+s) - g1 x - s * g2 x - s^2/2 * g3 x)) h (by simp)
      (fun s _ => ?_) l1 h ⟨hh, le_rfl⟩
    exact ((((hasDerivAt_pow 4 s).const_mul B).div_const 24).fun_sub
      ((((((R g g1 d1 s).sub_const (g x)).fun_sub ((hasDerivAt_id' s).mul_const (g1 x))).fun_sub
        (((hasDerivAt_pow 2 s).div_const 2).mul_const (g2 x))).fun_sub
          (((hasDerivAt_pow 3 s).div_const 6).mul_const (g3 x))).const_mul σ)).congr_deriv
            (by norm_num; ring)
  have p := side 1 (Or.inl rfl)
  have q := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- The same to the left. -/
theorem taylor_four_left (g g1 g2 g3 g4 : ℝ → ℝ) (x h B : ℝ) (hh : 0 ≤ h)
    (d1 : ∀ s, HasDerivAt g (g1 s) s) (d2 : ∀ s, HasDerivAt g1 (g2 s) s)
    (d3 : ∀ s, HasDerivAt g2 (g3 s) s) (d4 : ∀ s, HasDerivAt g3 (g4 s) s) (hB : ∀ s, |g4 s| ≤ B) :
    |g (x-h) - g x + h * g1 x - h^2/2 * g2 x + h^3/6 * g3 x| ≤ B * h^4/24 := by
  have flip (s : ℝ) : HasDerivAt (fun s => x - s) (-1) s := (hasDerivAt_id' s).const_sub x
  have t := taylor_four (fun s => g (x - s)) (fun s => -g1 (x - s)) (fun s => g2 (x - s))
    (fun s => -g3 (x - s)) (fun s => g4 (x - s)) 0 h B hh
    (fun s => ((d1 (x - s)).comp s (flip s)).congr_deriv (by ring))
    (fun s => (((d2 (x - s)).comp s (flip s)).fun_neg).congr_deriv (by ring))
    (fun s => ((d3 (x - s)).comp s (flip s)).congr_deriv (by ring))
    (fun s => (((d4 (x - s)).comp s (flip s)).fun_neg).congr_deriv (by ring)) (fun s => hB _)
  simp only [zero_add, sub_zero] at t
  rwa [show g (x-h) - g x - h * -g1 x - h^2/2 * g2 x - h^3/6 * -g3 x =
    g (x-h) - g x + h * g1 x - h^2/2 * g2 x + h^3/6 * g3 x by ring] at t

/-- Smooth data for a string, with bounds. `F j` bounds the derivative number `j` of the shape, and `c * G j`
bounds the derivative number `j - 1` of the velocity. -/
structure Data (c : ℝ) (f g : ℝ → ℝ) (F2 F4 G2 G3 G4 : ℝ) : Prop where
  speed : 0 < c
  shape : ContDiff ℝ 4 f
  push : ContDiff ℝ 3 g
  f2 : ∀ y, |iteratedDeriv 2 f y| ≤ F2
  f4 : ∀ y, |iteratedDeriv 4 f y| ≤ F4
  g1 : ∀ y, |iteratedDeriv 1 g y| ≤ c * G2
  g2 : ∀ y, |iteratedDeriv 2 g y| ≤ c * G3
  g3 : ∀ y, |iteratedDeriv 3 g y| ≤ c * G4

section Method
variable {c : ℝ} {f g : ℝ → ℝ} {F2 F4 G2 G3 G4 : ℝ}

/-- Derivative number `j + 1` of one half of the solution. -/
noncomputable def halfD (c σ : ℝ) (f g : ℝ → ℝ) (j : ℕ) (y : ℝ) : ℝ :=
  (iteratedDeriv (j+1) f y + σ * (iteratedDeriv j g y / c)) / 2

theorem half_chain0 (d : Data c f g F2 F4 G2 G3 G4) (σ y : ℝ) :
    HasDerivAt (half c σ f g) (halfD c σ f g 0 y) y := by
  have h := chain f 4 0 (by exact_mod_cast d.shape) (by norm_num) y
  rw [iteratedDeriv_zero] at h
  have := half_deriv c σ f (iteratedDeriv 1 f) g d.push.continuous y h
  unfold halfD
  rwa [iteratedDeriv_zero]

theorem half_chain (d : Data c f g F2 F4 G2 G3 G4) (σ y : ℝ) (j : ℕ) (hj : j < 3) :
    HasDerivAt (halfD c σ f g j) (halfD c σ f g (j+1) y) y :=
  ((chain f 4 (j+1) (by exact_mod_cast d.shape) (by omega) y).fun_add
    (((chain g 3 j (by exact_mod_cast d.push) hj y).div_const c).const_mul σ)).div_const 2

theorem ratio_bound {c a B : ℝ} (hc : 0 < c) (h : |a| ≤ c * B) : |a / c| ≤ B := by
  rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
  linarith

theorem half_four (d : Data c f g F2 F4 G2 G3 G4) (σ : ℝ) (hσ : |σ| = 1) (y : ℝ) :
    |halfD c σ f g 3 y| ≤ (F4 + G4)/2 := by
  unfold halfD
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 := d.f4 y
  have h2 := ratio_bound d.speed (d.g3 y)
  have h3 := abs_add_le (iteratedDeriv 4 f y) (σ * (iteratedDeriv 3 g y / c))
  rw [abs_mul, hσ, one_mul] at h3
  linarith

theorem split (d : Data c f g F2 F4 G2 G3 G4) (u : ℝ → ℝ → ℝ) (hu : WaveSolution c f g u) (x t : ℝ) :
    u x t = half c 1 f g (x + c * t) + half c (-1) f g (x - c * t) := by
  rw [wave_is_dalembert c d.speed f g (d.shape.of_le (by norm_num)) (d.push.of_le (by norm_num)) u hu,
    dalembert_halves c f g d.push.continuous]

/-- **Method error of one step.** `s = c dt`, and `a` is the number the program uses for `(s/h)²`. -/
theorem step_defect (d : Data c f g F2 F4 G2 G3 G4) (u : ℝ → ℝ → ℝ) (hu : WaveSolution c f g u)
    (x t dt h a : ℝ) (hdt : 0 ≤ dt) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    |u x (t + dt) - (2 * (1 - a) * u x t + a * (u (x+h) t + u (x-h) t) - u x (t - dt))| ≤
      |(c*dt)^2 - a * h^2| * (F2 + G2) + ((c*dt)^4 + a * h^4) * (F4 + G4)/12 := by
  have s0 : 0 ≤ c * dt := mul_nonneg d.speed.le hdt
  have T (σ : ℝ) (hσ : |σ| = 1) (y h : ℝ) (hh : 0 ≤ h) := taylor_second (half c σ f g)
    (halfD c σ f g 0) (halfD c σ f g 1) (halfD c σ f g 2) (halfD c σ f g 3) y h ((F4+G4)/2) hh
    (half_chain0 d σ) (fun y => half_chain d σ y 0 (by norm_num))
    (fun y => half_chain d σ y 1 (by norm_num)) (fun y => half_chain d σ y 2 (by norm_num))
    (half_four d σ hσ)
  have p1 := abs_le.mp (T 1 (by simp) (x + c*t) (c*dt) s0)
  have p2 := abs_le.mp (T (-1) (by simp) (x - c*t) (c*dt) s0)
  have q1 := abs_le.mp (T 1 (by simp) (x + c*t) h hh)
  have q2 := abs_le.mp (T (-1) (by simp) (x - c*t) h hh)
  obtain ⟨W, hW⟩ : ∃ W, W = halfD c 1 f g 1 (x + c*t) + halfD c (-1) f g 1 (x - c*t) := ⟨_, rfl⟩
  have W2 : |W| ≤ F2 + G2 := by
    have a1 := abs_le.mp (d.f2 (x + c*t))
    have a2 := abs_le.mp (d.f2 (x - c*t))
    have b1 := abs_le.mp (ratio_bound d.speed (d.g1 (x + c*t)))
    have b2 := abs_le.mp (ratio_bound d.speed (d.g1 (x - c*t)))
    rw [hW]
    unfold halfD
    rw [abs_le]
    constructor <;> linarith
  have main : |((c*dt)^2 - a * h^2) * W| ≤ |(c*dt)^2 - a * h^2| * (F2 + G2) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left W2 (abs_nonneg _)
  have m := abs_le.mp main
  simp only [split d u hu]
  rw [show x + c * (t + dt) = x + c*t + c*dt by ring, show x - c * (t + dt) = x - c*t - c*dt by ring,
    show x + c * (t - dt) = x + c*t - c*dt by ring, show x - c * (t - dt) = x - c*t + c*dt by ring,
    show x + h + c * t = x + c*t + h by ring, show x + h - c * t = x - c*t + h by ring,
    show x - h + c * t = x + c*t - h by ring, show x - h - c * t = x - c*t - h by ring]
  have r1 := mul_le_mul_of_nonneg_left q1.1 ha
  have r2 := mul_le_mul_of_nonneg_left q1.2 ha
  have r3 := mul_le_mul_of_nonneg_left q2.1 ha
  have r4 := mul_le_mul_of_nonneg_left q2.2 ha
  have eW : ((c*dt)^2 - a * h^2) * W = (c*dt)^2 * halfD c 1 f g 1 (x + c*t) +
      (c*dt)^2 * halfD c (-1) f g 1 (x - c*t) - a * (h^2 * halfD c 1 f g 1 (x + c*t)) -
        a * (h^2 * halfD c (-1) f g 1 (x - c*t)) := by rw [hW]; ring
  rw [eW] at m
  have e4 : ((c*dt)^4 + a * h^4) * (F4 + G4)/12 =
      2 * ((F4+G4)/2 * (c*dt)^4/12) + 2 * (a * ((F4+G4)/2 * h^4/12)) := by ring
  rw [e4, abs_le]
  constructor <;> linarith [m.1, m.2]

set_option maxHeartbeats 1000000 in
/-- **Method error of the first step.** -/
theorem first_defect (d : Data c f g F2 F4 G2 G3 G4) (u : ℝ → ℝ → ℝ) (hu : WaveSolution c f g u)
    (x dt h a : ℝ) (hdt : 0 ≤ dt) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    |u x dt - ((1 - a) * f x + dt * g x + a/2 * (f (x+h) + f (x-h)))| ≤
      |(c*dt)^2 - a * h^2| * F2/2 + (c*dt)^3 * G3/6 + ((c*dt)^4 + a * h^4) * (F4 + G4)/24 := by
  have c0 := d.speed
  have s0 : 0 ≤ c * dt := mul_nonneg c0.le hdt
  have G40 : 0 ≤ G4 := by
    have := (abs_nonneg _).trans (ratio_bound c0 (d.g3 0))
    exact this
  have p1 := taylor_four (half c 1 f g)
    (halfD c 1 f g 0) (halfD c 1 f g 1) (halfD c 1 f g 2) (halfD c 1 f g 3) x (c*dt) ((F4+G4)/2) s0
    (half_chain0 d 1) (fun y => half_chain d 1 y 0 (by norm_num))
    (fun y => half_chain d 1 y 1 (by norm_num)) (fun y => half_chain d 1 y 2 (by norm_num))
    (half_four d 1 (by simp))
  have p2 := taylor_four_left (half c (-1) f g)
    (halfD c (-1) f g 0) (halfD c (-1) f g 1) (halfD c (-1) f g 2) (halfD c (-1) f g 3) x (c*dt)
    ((F4+G4)/2) s0 (half_chain0 d (-1)) (fun y => half_chain d (-1) y 0 (by norm_num))
    (fun y => half_chain d (-1) y 1 (by norm_num)) (fun y => half_chain d (-1) y 2 (by norm_num))
    (half_four d (-1) (by simp))
  have fc (k : ℕ) (hk : k < 4) (y : ℝ) := chain f 4 k (by exact_mod_cast d.shape) hk y
  have q := taylor_second f (iteratedDeriv 1 f) (iteratedDeriv 2 f) (iteratedDeriv 3 f)
    (iteratedDeriv 4 f) x h F4 hh (fun y => by simpa using fc 0 (by norm_num) y)
    (fc 1 (by norm_num)) (fc 2 (by norm_num)) (fc 3 (by norm_num)) d.f4
  have main : |((c*dt)^2 - a * h^2) * iteratedDeriv 2 f x| ≤ |(c*dt)^2 - a * h^2| * F2 := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (d.f2 x) (abs_nonneg _)
  have third : |(c*dt)^3 * (iteratedDeriv 2 g x / c)| ≤ (c*dt)^3 * G3 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (ratio_bound c0 (d.g2 x)) (by positivity)
  have m := abs_le.mp main
  have m3 := abs_le.mp third
  have p1 := abs_le.mp p1
  have p2 := abs_le.mp p2
  have q := abs_le.mp q
  have r1 := mul_le_mul_of_nonneg_left q.1 ha
  have r2 := mul_le_mul_of_nonneg_left q.2 ha
  rw [split d u hu]
  have h0 : half c 1 f g x + half c (-1) f g x = f x := by
    unfold half
    ring
  have h1 : halfD c 1 f g 0 x - halfD c (-1) f g 0 x = g x / c := by
    unfold halfD
    rw [iteratedDeriv_zero]
    ring
  have h2 : halfD c 1 f g 1 x + halfD c (-1) f g 1 x = iteratedDeriv 2 f x := by
    unfold halfD
    ring
  have h3 : halfD c 1 f g 2 x - halfD c (-1) f g 2 x = iteratedDeriv 2 g x / c := by
    unfold halfD
    ring
  have hg : dt * g x = (c*dt) * (halfD c 1 f g 0 x - halfD c (-1) f g 0 x) := by
    rw [h1]
    field_simp
  have key : half c 1 f g (x + c*dt) + half c (-1) f g (x - c*dt) -
      ((1 - a) * f x + dt * g x + a/2 * (f (x+h) + f (x-h))) =
      (half c 1 f g (x + c*dt) - half c 1 f g x - c*dt * halfD c 1 f g 0 x -
        (c*dt)^2/2 * halfD c 1 f g 1 x - (c*dt)^3/6 * halfD c 1 f g 2 x) +
      (half c (-1) f g (x - c*dt) - half c (-1) f g x + c*dt * halfD c (-1) f g 0 x -
        (c*dt)^2/2 * halfD c (-1) f g 1 x + (c*dt)^3/6 * halfD c (-1) f g 2 x) +
      ((c*dt)^2 - a * h^2) * iteratedDeriv 2 f x / 2 +
      (c*dt)^3 * (iteratedDeriv 2 g x / c) / 6 -
      a * (f (x+h) + f (x-h) - 2 * f x - h^2 * iteratedDeriv 2 f x) / 2 := by
    rw [← h3, ← h2, hg]
    linear_combination (norm := ring) h0
  have a4 : 0 ≤ a * h^4 * G4 := by positivity
  have e4 : ((c*dt)^4 + a * h^4) * (F4 + G4)/24 =
      2 * ((F4+G4)/2 * (c*dt)^4/24) + a * (F4 * h^4/12)/2 + a * h^4 * G4/24 := by ring
  rw [key, e4, abs_le]
  constructor <;> linarith [m.1, m.2, m3.1, m3.2, p1.1, p1.2, p2.1, p2.2]
end Method

end FluxWitnessP9
