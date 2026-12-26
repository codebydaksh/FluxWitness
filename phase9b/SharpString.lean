import Leapfrog

/-! A sharper method error for the string of Phase 9.

The time difference and the space difference of an exact solution nearly cancel. With `s = c dt` the method error of one
step is at most `s² |h² - s²| / 12` times the bound of the fourth derivatives, plus the gap between stored and intended
parameters. It is zero at the largest timestep `s = h`. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP9b
open Set FluxWitnessP7 FluxWitnessP9
open FluxWitnessP2 (dec Fin64)

/-- The even second difference around a point. -/
def second (g : ℝ → ℝ) (x r : ℝ) : ℝ := g (x+r) + g (x-r) - 2 * g x

section Taylor
variable (g g1 g2 g3 g4 : ℝ → ℝ) (x : ℝ)

theorem shift_right (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (s : ℝ) :
    HasDerivAt (fun s => f (x+s)) (f' (x+s)) s :=
  ((hf (x+s)).comp s ((hasDerivAt_id' s).const_add x)).congr_deriv (by ring)

theorem shift_left (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (s : ℝ) :
    HasDerivAt (fun s => f (x-s)) (-f' (x-s)) s :=
  ((hf (x-s)).comp s ((hasDerivAt_id' s).const_sub x)).congr_deriv (by ring)

theorem second_deriv (d1 : ∀ s, HasDerivAt g (g1 s) s) (r : ℝ) :
    HasDerivAt (second g x) (g1 (x+r) - g1 (x-r)) r :=
  (((shift_right x g g1 d1 r).fun_add (shift_left x g g1 d1 r)).sub_const (2 * g x)).congr_deriv (by ring)

/-- The size of the second difference. -/
theorem second_bound (B r : ℝ) (hr : 0 ≤ r) (d1 : ∀ s, HasDerivAt g (g1 s) s)
    (d2 : ∀ s, HasDerivAt g1 (g2 s) s) (hB : ∀ s, |g2 s| ≤ B) : |second g x r| ≤ B * r^2 := by
  have side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : 0 ≤ B * r^2 - σ * second g x r := by
    have l1 (s : ℝ) (hs : s ∈ Icc 0 r) : 0 ≤ 2 * B * s - σ * (g1 (x+s) - g1 (x-s)) := by
      refine nonneg_of_deriv (fun s => 2 * B * s - σ * (g1 (x+s) - g1 (x-s)))
        (fun s => 2 * B - σ * (g2 (x+s) + g2 (x-s))) r (by simp) (fun s _ => ?_) (fun s _ => ?_) s hs
      · exact (((hasDerivAt_id' s).const_mul (2 * B)).fun_sub
          (((shift_right x g1 g2 d2 s).fun_sub (shift_left x g1 g2 d2 s)).const_mul σ)).congr_deriv (by ring)
      · have p := abs_le.mp (hB (x+s))
        have q := abs_le.mp (hB (x-s))
        rcases hσ with e | e <;> subst e <;> linarith
    refine nonneg_of_deriv (fun s => B * s^2 - σ * second g x s)
      (fun s => 2 * B * s - σ * (g1 (x+s) - g1 (x-s))) r (by simp [second]; ring_nf; simp) (fun s _ => ?_) l1 r
      ⟨hr, le_rfl⟩
    exact (((hasDerivAt_pow 2 s).const_mul B).fun_sub ((second_deriv g g1 x d1 s).const_mul σ)).congr_deriv
      (by norm_num; ring)
  have p := side 1 (Or.inl rfl)
  have q := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- **Two second differences nearly cancel after scaling.** -/
theorem second_scaled (B θ r : ℝ) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (hr : 0 ≤ r) (d1 : ∀ s, HasDerivAt g (g1 s) s)
    (d2 : ∀ s, HasDerivAt g1 (g2 s) s) (d3 : ∀ s, HasDerivAt g2 (g3 s) s) (d4 : ∀ s, HasDerivAt g3 (g4 s) s)
    (hB : ∀ s, |g4 s| ≤ B) :
    |second g x (θ * r) - θ^2 * second g x r| ≤ θ^2 * (1 - θ^2) * r^4 * B/12 := by
  have scale (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (s : ℝ) :
      HasDerivAt (fun s => f (θ * s)) (θ * f' (θ * s)) s :=
    ((hf (θ * s)).comp s ((hasDerivAt_id' s).const_mul θ)).congr_deriv (by ring)
  have side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      0 ≤ θ^2 * (1 - θ^2) * r^4 * B/12 - σ * (second g x (θ * r) - θ^2 * second g x r) := by
    -- third difference
    have a3 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ 2 * B * s - -σ * (g3 (x+s) - g3 (x-s)) := by
      refine nonneg_of_deriv (fun s => 2 * B * s - -σ * (g3 (x+s) - g3 (x-s)))
        (fun s => 2 * B - -σ * (g4 (x+s) + g4 (x-s))) s (by simp) (fun s _ => ?_) (fun s _ => ?_) s
        ⟨hs, le_rfl⟩
      · exact (((hasDerivAt_id' s).const_mul (2 * B)).fun_sub
          (((shift_right x g3 g4 d4 s).fun_sub (shift_left x g3 g4 d4 s)).const_mul (-σ))).congr_deriv (by ring)
      · have p := abs_le.mp (hB (x+s))
        have q := abs_le.mp (hB (x-s))
        rcases hσ with e | e <;> subst e <;> linarith
    have e2 (s : ℝ) : HasDerivAt (fun s => g2 (x+s) + g2 (x-s)) (g3 (x+s) - g3 (x-s)) s :=
      ((shift_right x g2 g3 d3 s).fun_add (shift_left x g2 g3 d3 s)).congr_deriv (by ring)
    -- second derivatives at two radii
    have a2 (t s : ℝ) (ht : 0 ≤ t) (hs : t ≤ s) :
        0 ≤ B * (s^2 - t^2) - σ * ((g2 (x+t) + g2 (x-t)) - (g2 (x+s) + g2 (x-s))) := by
      have h := nonneg_of_deriv
        (fun y => B * ((t+y)^2 - t^2) - σ * ((g2 (x+t) + g2 (x-t)) - (g2 (x+(t+y)) + g2 (x-(t+y)))))
        (fun y => 2 * B * (t+y) - -σ * (g3 (x+(t+y)) - g3 (x-(t+y)))) (s-t) (by simp) (fun y _ => ?_)
        (fun y hy => a3 (t+y) (by linarith [hy.1])) (s-t) ⟨by linarith, le_rfl⟩
      · simpa using h
      · have p := shift_right t (fun s => g2 (x+s) + g2 (x-s)) _ e2 y
        have q : HasDerivAt (fun y => (t+y)^2) (2 * (t+y)) y :=
          (((hasDerivAt_id' y).const_add t).fun_pow 2).congr_deriv (by norm_num)
        exact (((q.sub_const (t^2)).const_mul B).fun_sub
          ((p.const_sub (g2 (x+t) + g2 (x-t))).const_mul σ)).congr_deriv (by ring)
    have e1 (s : ℝ) : HasDerivAt (fun s => g1 (x+s) - g1 (x-s)) (g2 (x+s) + g2 (x-s)) s :=
      ((shift_right x g1 g2 d2 s).fun_sub (shift_left x g1 g2 d2 s)).congr_deriv (by ring)
    have l1 (s : ℝ) (hs : s ∈ Icc 0 r) : 0 ≤ θ^2 * (1 - θ^2) * s^3 * B/3 -
        σ * (θ * (g1 (x+θ*s) - g1 (x-θ*s)) - θ^2 * (g1 (x+s) - g1 (x-s))) := by
      refine nonneg_of_deriv (fun s => θ^2 * (1 - θ^2) * s^3 * B/3 -
          σ * (θ * (g1 (x+θ*s) - g1 (x-θ*s)) - θ^2 * (g1 (x+s) - g1 (x-s))))
        (fun s => θ^2 * (B * (s^2 - (θ*s)^2) -
          σ * ((g2 (x+θ*s) + g2 (x-θ*s)) - (g2 (x+s) + g2 (x-s))))) r (by simp) (fun s _ => ?_)
        (fun s hs => mul_nonneg (sq_nonneg θ) (a2 (θ*s) s (mul_nonneg θ0 hs.1)
          (mul_le_of_le_one_left hs.1 θ1))) s hs
      have p := scale (fun s => g1 (x+s) - g1 (x-s)) _ e1 s
      exact ((((((hasDerivAt_pow 3 s).const_mul (θ^2 * (1 - θ^2))).mul_const B).div_const 3)).fun_sub
        (((p.const_mul θ).fun_sub ((e1 s).const_mul (θ^2))).const_mul σ)).congr_deriv (by norm_num; ring)
    refine nonneg_of_deriv (fun s => θ^2 * (1 - θ^2) * s^4 * B/12 -
        σ * (second g x (θ * s) - θ^2 * second g x s)) (fun s => θ^2 * (1 - θ^2) * s^3 * B/3 -
        σ * (θ * (g1 (x+θ*s) - g1 (x-θ*s)) - θ^2 * (g1 (x+s) - g1 (x-s)))) r
      (by
        have z : second g x 0 = 0 := by unfold second; simp; ring
        simp [z]) (fun s _ => ?_) l1 r ⟨hr, le_rfl⟩
    have p := scale (second g x) _ (second_deriv g g1 x d1) s
    exact ((((((hasDerivAt_pow 4 s).const_mul (θ^2 * (1 - θ^2))).mul_const B).div_const 12)).fun_sub
      ((p.fun_sub ((second_deriv g g1 x d1 s).const_mul (θ^2))).const_mul σ)).congr_deriv (by norm_num; ring)
  have p := side 1 (Or.inl rfl)
  have q := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

/-- Time step `s` against space step `h`, whichever is larger. -/
theorem second_compare (B s h : ℝ) (hs : 0 ≤ s) (hh : 0 < h) (d1 : ∀ s, HasDerivAt g (g1 s) s)
    (d2 : ∀ s, HasDerivAt g1 (g2 s) s) (d3 : ∀ s, HasDerivAt g2 (g3 s) s) (d4 : ∀ s, HasDerivAt g3 (g4 s) s)
    (hB : ∀ s, |g4 s| ≤ B) :
    |second g x s - s^2/h^2 * second g x h| ≤ s^2 * |h^2 - s^2| * B/12 := by
  rcases le_total s h with c | c
  · have t := second_scaled g g1 g2 g3 g4 x B (s/h) h (by positivity) ((div_le_one hh).mpr c) hh.le d1 d2 d3 d4 hB
    rw [abs_of_nonneg (by nlinarith : 0 ≤ h^2 - s^2)]
    have e1 : s/h * h = s := by field_simp
    have e2 : (s/h)^2 * (1 - (s/h)^2) * h^4 * B/12 = s^2 * (h^2 - s^2) * B/12 := by field_simp
    rwa [e1, e2, div_pow] at t
  · have s0 : 0 < s := hh.trans_le c
    have t := second_scaled g g1 g2 g3 g4 x B (h/s) s (by positivity) ((div_le_one s0).mpr c) hs d1 d2 d3 d4 hB
    have e1 : h/s * s = h := by field_simp
    rw [e1] at t
    have e3 : second g x s - s^2/h^2 * second g x h =
        -(s^2/h^2) * (second g x h - (h/s)^2 * second g x s) := by
      field_simp
      ring
    rw [e3, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    have t2 := mul_le_mul_of_nonneg_left t (show 0 ≤ s^2/h^2 by positivity)
    refine t2.trans (le_of_eq ?_)
    rw [abs_of_nonpos (by nlinarith : h^2 - s^2 ≤ 0)]
    field_simp
    ring

/-- The odd difference, for the starting velocity. -/
theorem odd_third (B r : ℝ) (hr : 0 ≤ r) (d1 : ∀ s, HasDerivAt g (g1 s) s) (d2 : ∀ s, HasDerivAt g1 (g2 s) s)
    (d3 : ∀ s, HasDerivAt g2 (g3 s) s) (hB : ∀ s, |g3 s| ≤ B) :
    |(g (x+r) - g (x-r))/2 - r * g1 x| ≤ B * r^3/6 := by
  have side (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : 0 ≤ B * r^3/6 - σ * ((g (x+r) - g (x-r))/2 - r * g1 x) := by
    have l2 (s : ℝ) (hs : s ∈ Icc 0 r) : 0 ≤ B * s - σ * ((g2 (x+s) - g2 (x-s))/2) := by
      refine nonneg_of_deriv (fun s => B * s - σ * ((g2 (x+s) - g2 (x-s))/2))
        (fun s => B - σ * ((g3 (x+s) + g3 (x-s))/2)) r (by simp) (fun s _ => ?_) (fun s _ => ?_) s hs
      · exact (((hasDerivAt_id' s).const_mul B).fun_sub ((((shift_right x g2 g3 d3 s).fun_sub
          (shift_left x g2 g3 d3 s)).div_const 2).const_mul σ)).congr_deriv (by ring)
      · have p := abs_le.mp (hB (x+s))
        have q := abs_le.mp (hB (x-s))
        rcases hσ with e | e <;> subst e <;> linarith
    have l1 (s : ℝ) (hs : s ∈ Icc 0 r) : 0 ≤ B * s^2/2 - σ * ((g1 (x+s) + g1 (x-s))/2 - g1 x) := by
      refine nonneg_of_deriv (fun s => B * s^2/2 - σ * ((g1 (x+s) + g1 (x-s))/2 - g1 x))
        (fun s => B * s - σ * ((g2 (x+s) - g2 (x-s))/2)) r (by simp) (fun s _ => ?_) l2 s hs
      exact ((((hasDerivAt_pow 2 s).const_mul B).div_const 2).fun_sub ((((((shift_right x g1 g2 d2 s).fun_add
        (shift_left x g1 g2 d2 s)).div_const 2)).sub_const (g1 x)).const_mul σ)).congr_deriv (by norm_num; ring)
    refine nonneg_of_deriv (fun s => B * s^3/6 - σ * ((g (x+s) - g (x-s))/2 - s * g1 x))
      (fun s => B * s^2/2 - σ * ((g1 (x+s) + g1 (x-s))/2 - g1 x)) r (by simp) (fun s _ => ?_) l1 r ⟨hr, le_rfl⟩
    exact ((((hasDerivAt_pow 3 s).const_mul B).div_const 6).fun_sub ((((((shift_right x g g1 d1 s).fun_sub
      (shift_left x g g1 d1 s)).div_const 2)).fun_sub ((hasDerivAt_id' s).mul_const (g1 x))).const_mul
        σ)).congr_deriv (by norm_num; ring)
  have p := side 1 (Or.inl rfl)
  have q := side (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith
end Taylor

/-! ### The method error of the string -/

/-- Sharp method error of one step, and of the first step. `a` is the stored `(c dt / h)²`. -/
noncomputable def sharpStep (c dt h a F2 F4 G2 G4 : ℝ) : ℝ :=
  |(c*dt)^2 - a * h^2| * (F2 + G2) + (c*dt)^2 * |h^2 - (c*dt)^2| * (F4 + G4)/12

noncomputable def sharpStart (c dt h a F2 F4 G3 : ℝ) : ℝ :=
  |(c*dt)^2 - a * h^2| * F2/2 + (c*dt)^2 * |h^2 - (c*dt)^2| * F4/24 + (c*dt)^3 * G3/6

section Method
variable {c : ℝ} {f g : ℝ → ℝ} {F2 F4 G2 G3 G4 : ℝ}

/-- One stored parameter against the exact ratio, for one function. -/
theorem second_stored (p p1 p2 p3 p4 : ℝ → ℝ) (x B2 B4 s h a : ℝ) (hs : 0 ≤ s) (hh : 0 < h)
    (d1 : ∀ s, HasDerivAt p (p1 s) s) (d2 : ∀ s, HasDerivAt p1 (p2 s) s) (d3 : ∀ s, HasDerivAt p2 (p3 s) s)
    (d4 : ∀ s, HasDerivAt p3 (p4 s) s) (hB2 : ∀ s, |p2 s| ≤ B2) (hB4 : ∀ s, |p4 s| ≤ B4) :
    |second p x s - a * second p x h| ≤ |s^2 - a * h^2| * B2 + s^2 * |h^2 - s^2| * B4/12 := by
  have t1 := second_compare p p1 p2 p3 p4 x B4 s h hs hh d1 d2 d3 d4 hB4
  have t2 := second_bound p p1 p2 x B2 h hh.le d1 d2 hB2
  have e : second p x s - a * second p x h =
      (second p x s - s^2/h^2 * second p x h) + (s^2/h^2 - a) * second p x h := by ring
  have t3 : |(s^2/h^2 - a) * second p x h| ≤ |s^2 - a * h^2| * B2 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left t2 (abs_nonneg _)).trans (le_of_eq ?_)
    have : s^2 - a * h^2 = (s^2/h^2 - a) * h^2 := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < h^2)]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (by linarith)

theorem half_two (d : Data c f g F2 F4 G2 G3 G4) (σ : ℝ) (hσ : |σ| = 1) (y : ℝ) :
    |halfD c σ f g 1 y| ≤ (F2 + G2)/2 := by
  unfold halfD
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 := d.f2 y
  have h2 := ratio_bound d.speed (d.g1 y)
  have h3 := abs_add_le (iteratedDeriv 2 f y) (σ * (iteratedDeriv 1 g y / c))
  rw [abs_mul, hσ, one_mul] at h3
  linarith

/-- **Sharp method error of one step.** It is zero when `c dt = h` and `a = 1`. -/
theorem step_sharp (d : Data c f g F2 F4 G2 G3 G4) (u : ℝ → ℝ → ℝ) (hu : WaveSolution c f g u)
    (x t dt h a : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h) :
    |u x (t + dt) - (2 * (1 - a) * u x t + a * (u (x+h) t + u (x-h) t) - u x (t - dt))| ≤
      sharpStep c dt h a F2 F4 G2 G4 := by
  have s0 : 0 ≤ c * dt := mul_nonneg d.speed.le hdt
  have T (σ : ℝ) (hσ : |σ| = 1) (y : ℝ) := second_stored (half c σ f g) (halfD c σ f g 0) (halfD c σ f g 1)
    (halfD c σ f g 2) (halfD c σ f g 3) y ((F2+G2)/2) ((F4+G4)/2) (c*dt) h a s0 hh (half_chain0 d σ)
    (fun y => half_chain d σ y 0 (by norm_num)) (fun y => half_chain d σ y 1 (by norm_num))
    (fun y => half_chain d σ y 2 (by norm_num)) (half_two d σ hσ) (half_four d σ hσ)
  have p := T 1 (by simp) (x + c*t)
  have q := T (-1) (by simp) (x - c*t)
  simp only [split d u hu]
  rw [show x + c * (t + dt) = x + c*t + c*dt by ring, show x - c * (t + dt) = x - c*t - c*dt by ring,
    show x + c * (t - dt) = x + c*t - c*dt by ring, show x - c * (t - dt) = x - c*t + c*dt by ring,
    show x + h + c * t = x + c*t + h by ring, show x + h - c * t = x - c*t + h by ring,
    show x - h + c * t = x + c*t - h by ring, show x - h - c * t = x - c*t - h by ring]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans ((add_le_add p q).trans (le_of_eq ?_)))
  · congr 1
    unfold second
    ring
  · unfold sharpStep
    ring

/-- **Sharp method error of the first step.** For zero velocity it is zero when `c dt = h` and `a = 1`. -/
theorem start_sharp (d : Data c f g F2 F4 G2 G3 G4) (u : ℝ → ℝ → ℝ) (hu : WaveSolution c f g u)
    (x dt h a : ℝ) (hdt : 0 ≤ dt) (hh : 0 < h) :
    |u x dt - ((1 - a) * f x + dt * g x + a/2 * (f (x+h) + f (x-h)))| ≤ sharpStart c dt h a F2 F4 G3 := by
  have c0 := d.speed
  have s0 : 0 ≤ c * dt := mul_nonneg c0.le hdt
  have fc (k : ℕ) (hk : k < 4) (y : ℝ) := chain f 4 k (by exact_mod_cast d.shape) hk y
  have gc (k : ℕ) (hk : k < 3) (y : ℝ) := chain g 3 k (by exact_mod_cast d.push) hk y
  have p := second_stored f (iteratedDeriv 1 f) (iteratedDeriv 2 f) (iteratedDeriv 3 f) (iteratedDeriv 4 f) x
    F2 F4 (c*dt) h a s0 hh (fun y => by simpa using fc 0 (by norm_num) y) (fc 1 (by norm_num))
    (fc 2 (by norm_num)) (fc 3 (by norm_num)) d.f2 d.f4
  have dI (y : ℝ) : HasDerivAt (fun y => (∫ z in 0..y, g z)/c) (g y / c) y :=
    (d.push.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt.div_const c
  have q := odd_third (fun y => (∫ z in 0..y, g z)/c) (fun y => g y / c) (fun y => iteratedDeriv 1 g y / c)
    (fun y => iteratedDeriv 2 g y / c) x G3 (c*dt) s0 dI
    (fun y => (by simpa using gc 0 (by norm_num) y : HasDerivAt g (iteratedDeriv 1 g y) y).div_const c)
    (fun y => (gc 1 (by norm_num) y).div_const c) (fun y => ratio_bound c0 (d.g2 y))
  rw [split d u hu]
  have key : half c 1 f g (x + c*dt) + half c (-1) f g (x - c*dt) -
      ((1 - a) * f x + dt * g x + a/2 * (f (x+h) + f (x-h))) =
      (second f x (c*dt) - a * second f x h)/2 + (((∫ z in 0..(x + c*dt), g z)/c -
        (∫ z in 0..(x - c*dt), g z)/c)/2 - c*dt * (g x / c)) := by
    unfold half second
    have : c * dt * (g x / c) = dt * g x := by field_simp
    rw [this]
    ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold sharpStart
  linarith
end Method

/-! ### The string as a scheme of the general kind -/

/-- The inner points of the string. -/
abbrev Inner (N : ℕ) := {m : ℕ // 0 < m ∧ m < N}

/-- Values at the inner points, continued by 0. -/
def full {N : ℕ} (v : Inner N → ℝ) (m : ℕ) : ℝ := if h : 0 < m ∧ m < N then v ⟨m, h⟩ else 0

/-- One step of the string. -/
def stringMap (N : ℕ) (a : ℝ) : Module.End ℝ (Inner N → ℝ) where
  toFun v := fun i => 2 * (1 - a) * v i + a * (full v (i.val+1) + full v (i.val-1))
  map_add' v w := by
    have e (m : ℕ) : full (v + w) m = full v m + full w m := by
      unfold full
      split_ifs <;> simp
    funext i
    simp only [Pi.add_apply, e]
    ring
  map_smul' r v := by
    have e (m : ℕ) : full (r • v) m = r * full v m := by
      unfold full
      split_ifs <;> simp
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, e, RingHom.id_apply]
    ring

theorem string_tame (N : ℕ) (hN : 2 ≤ N) (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) : Tame (stringMap N a) := by
  intro k v B hv i
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hv i)
  have f0 (w : Inner N → ℝ) : full w 0 = 0 := by simp [full]
  have fN (w : Inner N → ℝ) : full w N = 0 := by simp [full]
  have key : ∀ k, oddExt N (full (respond (stringMap N a) k v)) = push a k (oddExt N (full v)) ∧
      oddExt N (full (respond (stringMap N a) (k+1) v)) = push a (k+1) (oddExt N (full v)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, funext fun j => ?_⟩
      have h := oddExt_step N hN a (full (stringMap N a v)) (full v) (fun _ => 0) (fun _ => 0) (f0 _) (fN _)
        (f0 _) (fN _) rfl rfl rfl rfl (fun m m0 m1 => by
          rw [full, dite_eq_left ⟨m0, m1⟩]
          show 2 * (1 - a) * v ⟨m, _⟩ + _ = _
          rw [show v ⟨m, ⟨m0, m1⟩⟩ = full v m by rw [full, dite_eq_left ⟨m0, m1⟩]]
          ring) j
      have z : oddExt N (fun _ => 0) j = 0 := by simp [oddExt]
      rw [z, sub_zero, add_zero] at h
      exact h
    | succ k ih =>
      refine ⟨ih.2, funext fun j => ?_⟩
      have h := oddExt_step N hN a (full (respond (stringMap N a) (k+2) v)) (full (respond (stringMap N a) (k+1) v))
        (full (respond (stringMap N a) k v)) (fun _ => 0) (f0 _) (fN _) (f0 _) (fN _) (f0 _) (fN _) rfl rfl
        (fun m m0 m1 => by
          have e (w : Inner N → ℝ) : full w m = w ⟨m, ⟨m0, m1⟩⟩ := by rw [full, dite_eq_left ⟨m0, m1⟩]
          rw [e, e, e, add_zero]
          rfl) j
      have z : oddExt N (fun _ => 0) j = 0 := by simp [oddExt]
      rw [z, add_zero, ih.1, ih.2] at h
      exact h
  have b := push_bound a a0 a1 (oddExt N (full v)) B (oddExt_bound N (by omega) _ _ fun m _ => by
    unfold full
    split_ifs with h
    · exact hv _
    · rw [abs_zero]
      exact B0) k (i.val:ℤ)
  rw [← (key k).1] at b
  have e : oddExt N (full (respond (stringMap N a) k v)) (i.val:ℤ) = respond (stringMap N a) k v i := by
    have := i.2
    unfold oddExt
    rw [Int.emod_eq_of_lt (by omega) (by omega), ite_eq_left (by omega), Int.toNat_natCast, full,
      dite_eq_left i.2]
  rwa [e] at b

/-- **Total error of the string with the sharp method error.** The program and all conditions are those of
`wave_error`. Only `E` is smaller. -/
theorem wave_error_sharp (N : ℕ) (hN : 2 ≤ N) (L c dt : ℝ) (hL : 0 < L) (hdt : 0 ≤ dt) (f g : ℝ → ℝ)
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
    (hE : ε0 + K * (2 * ε0 + ω + sharpStart c dt (L/N) (dec r) F2 F4 G3) +
      K * (K - 1) / 2 * sharpStep c dt (L/N) (dec r) F2 F4 G2 G4 ≤ E) :
    ∀ k, k ≤ K → (string r w u k).size = N + 1 ∧ ∀ m : ℕ, m ≤ N →
      Fin64 ((string r w u k).getD m 0) ∧
        |dec ((string r w u k).getD m 0) - U (m * (L/N)) (k * dt)| ≤
          E + 25 * K * (K+1) * (A + E) / 2^53 := by
  obtain ⟨h, hh⟩ : ∃ h, h = L/N := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = dec r := ⟨_, rfl⟩
  simp only [← hh, ← ha] at start wstart size hE r0 r1 ⊢
  have N0 : (0:ℝ) < N := by
    have : 0 < N := by omega
    exact_mod_cast this
  have h0 : 0 < h := by rw [hh]; positivity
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
  have τ0 : 0 ≤ sharpStep c dt h a F2 F4 G2 G4 := by
    unfold sharpStep
    positivity
  have τ10 : 0 ≤ sharpStart c dt h a F2 F4 G3 := by
    unfold sharpStart
    positivity
  have rok : Fin64 r ∧ |dec r| ≤ 1 := ⟨hr, by rw [← ha, abs_of_nonneg r0]; exact r1⟩
  have sizes := string_size r w u (N+1) hu
  have f2 := data.shape.of_le (show (2:WithTop ℕ∞) ≤ 4 by norm_num)
  have g1 := data.push.of_le (show (1:WithTop ℕ∞) ≤ 3 by norm_num)
  have endsU (t : ℝ) : U ((0:ℕ) * h) t = 0 ∧ U (N * h) t = 0 := by
    refine ⟨?_, ?_⟩
    · rw [Nat.cast_zero, zero_mul]
      exact fixed_end c c0 f g f2 g1 U hU 0 f0 g0 _
    · rw [hNL]
      exact fixed_end c c0 f g f2 g1 U hU L fL gL _
  have endsP (k : ℕ) : (Fin64 ((string r w u k).getD 0 0) ∧ dec ((string r w u k).getD 0 0) = 0) ∧
      Fin64 ((string r w u k).getD N 0) ∧ dec ((string r w u k).getD N 0) = 0 := by
    rcases k with _ | _ | k
    · exact ⟨⟨fin 0 (by omega), end0⟩, fin N le_rfl, endN⟩
    · rw [string_one, firstStep, hu, inner_get _ _ _ (by omega), inner_get _ _ _ (by omega)]
      simp only [true_or, or_true, ite_true]
      exact ⟨zero_ok, zero_ok⟩
    · rw [string_next, nextStep, (sizes k).2, inner_get _ _ _ (by omega), inner_get _ _ _ (by omega)]
      simp only [true_or, or_true, ite_true]
      exact ⟨zero_ok, zero_ok⟩
  have near (m : ℕ) (hm : 0 < m) : ((m-1 : ℕ):ℝ) * h = m * h - h ∧ ((m+1 : ℕ):ℝ) * h = m * h + h := by
    have : ((m-1 : ℕ):ℝ) = m - 1 := by
      rw [Nat.cast_sub hm]
      norm_num
    constructor
    · rw [this]
      ring
    · push_cast
      ring
  -- values at a neighbour, which may be an end
  have fullP (k m : ℕ) (hm : m ≤ N) : full (N := N) (fun i => dec ((string r w u k).getD i.val 0)) m =
      dec ((string r w u k).getD m 0) := by
    unfold full
    split_ifs with q
    · rfl
    · rcases Nat.eq_zero_or_pos m with e | e
      · rw [e, (endsP k).1.2]
      · rw [show m = N by omega, (endsP k).2.2]
  have fullU (t : ℝ) (m : ℕ) (hm : m ≤ N) : full (N := N) (fun i => U (i.val * h) t) m = U (m * h) t := by
    unfold full
    split_ifs with q
    · rfl
    · rcases Nat.eq_zero_or_pos m with e | e
      · rw [e, (endsU t).1]
      · rw [show m = N by omega, (endsU t).2]
  have bounded (k : ℕ) (M : ℝ) (M0 : 0 ≤ M) (good : ∀ i : Inner N, Fin64 ((string r w u k).getD i.val 0) ∧
      |dec ((string r w u k).getD i.val 0)| ≤ M) (m : ℕ) (hm : m ≤ N) : Fin64 ((string r w u k).getD m 0) ∧
        |dec ((string r w u k).getD m 0)| ≤ M := by
    by_cases q : 0 < m ∧ m < N
    · exact good ⟨m, q⟩
    · rcases Nat.eq_zero_or_pos m with e | e
      · rw [e, (endsP k).1.2, abs_zero]
        exact ⟨(endsP k).1.1, M0⟩
      · rw [show m = N by omega, (endsP k).2.2, abs_zero]
        exact ⟨(endsP k).2.1, M0⟩
  have main := leapfrog_error (stringMap N a) (string_tame N hN a r0 r1)
    (fun k i => (string r w u k).getD i.val 0) (fun k i => U (i.val * h) (k * dt)) K 25 ε0
    (ε0 + ω + sharpStart c dt h a F2 F4 G3) (sharpStep c dt h a F2 F4 G2 G4) A E (by norm_num)
    (by
      have k1 : (K:ℝ) ≤ 2^24 := by exact_mod_cast hK
      have k0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
      nlinarith) ε00 (by positivity) τ0 hA hAE (fun k hk i => size k hk i.val i.2.2.le)
    (fun i => by
      rw [Nat.cast_zero, zero_mul, hU.start]
      exact ⟨fin i.val i.2.2.le, start i.val i.2.2.le⟩)
    (fun _ M M0 M1 AM good i => by
      obtain ⟨m, m0, m1⟩ := i
      have Mp : 0 ≤ M := A0.le.trans AM
      have b := bounded 0 M Mp good
      have R := first_rounding M0 M1 rok ⟨(wfin m m0 m1).1, (wfin m m0 m1).2.trans AM⟩ (b m m1.le)
        (b (m-1) (by omega)) (b (m+1) (by omega))
      have e : (string r w u 1).getD m 0 = firstCell r (w.getD m 0) ((string r w u 0).getD m 0)
          ((string r w u 0).getD (m-1) 0) ((string r w u 0).getD (m+1) 0) := by
        rw [string_one, firstStep, hu, inner_get _ _ _ (by omega), ite_eq_right (by omega)]
        rfl
      dsimp only
      rw [e]
      refine ⟨R.1, ?_⟩
      have t := start_sharp data U hU (m * h) dt h a hdt h0
      have s1 := start m m1.le
      have s2 := start (m-1) (by omega)
      have s3 := start (m+1) (by omega)
      rw [(near m m0).1] at s2
      rw [(near m m0).2] at s3
      have s4 := wstart m m0 m1
      have R2 := R.2
      rw [← ha] at R2
      rw [Nat.cast_one, one_mul]
      rw [string_zero] at R2 ⊢
      generalize dec (firstCell r (w.getD m 0) (u.getD m 0) (u.getD (m-1) 0) (u.getD (m+1) 0)) = Z at R2 ⊢
      generalize dec (u.getD m 0) = p1 at s1 R2
      generalize dec (u.getD (m-1) 0) = p2 at s2 R2
      generalize dec (u.getD (m+1) 0) = p3 at s3 R2
      generalize dec (w.getD m 0) = p4 at s4 R2
      generalize f (m * h) = u1 at s1 t
      generalize f (m * h - h) = u2 at s2 t
      generalize f (m * h + h) = u3 at s3 t
      generalize dt * g (m * h) = u4 at s4 t
      generalize U (m * h) dt = W at t ⊢
      have d1 : |(1 - a) * (p1 - u1)| ≤ (1 - a) * ε0 := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - a)]
        exact mul_le_mul_of_nonneg_left s1 (by linarith)
      have d2 : |a * ((p2 - u2) + (p3 - u3))| ≤ a * (2 * ε0) := by
        rw [abs_mul, abs_of_nonneg r0]
        exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) r0
      have key : Z - W = (Z - (p1 + p4 + 1/2 * (a * ((p2 - p1) + (p3 - p1))))) + (1 - a) * (p1 - u1) +
          1/2 * (a * ((p2 - u2) + (p3 - u3))) + (p4 - u4) - (W - ((1 - a) * u1 + u4 + a/2 * (u3 + u2))) := by ring
      have d1 := abs_le.mp d1
      have d2 := abs_le.mp d2
      have s4 := abs_le.mp s4
      have R2 := abs_le.mp R2
      have t := abs_le.mp t
      have small : 15 * (1/2^53 * M) ≤ 25 * (1/2^53 * M) := by
        have : 0 ≤ 1/2^53 * M := by positivity
        linarith
      rw [key, abs_le]
      constructor <;> linarith [d1.1, d1.2, d2.1, d2.2, s4.1, s4.2, R2.1, R2.2, t.1, t.2])
    (fun k _ M M0 M1 good0 good1 i => by
      obtain ⟨m, m0, m1⟩ := i
      have Mp : 0 ≤ M := le_trans (by positivity) M0
      have b0 := bounded k M Mp good0
      have b1 := bounded (k+1) M Mp good1
      have R := string_rounding M0 M1 rok (b0 m m1.le) (b1 m m1.le) (b1 (m-1) (by omega)) (b1 (m+1) (by omega))
      have e : (string r w u (k+2)).getD m 0 = stringCell r ((string r w u k).getD m 0)
          ((string r w u (k+1)).getD m 0) ((string r w u (k+1)).getD (m-1) 0)
            ((string r w u (k+1)).getD (m+1) 0) := by
        rw [string_next, nextStep, (sizes k).2, inner_get _ _ _ (by omega), ite_eq_right (by omega)]
      dsimp only
      rw [e]
      refine ⟨R.1, ?_⟩
      have R2 := R.2
      rw [← ha] at R2
      show |_ - (2 * (1 - a) * dec ((string r w u (k+1)).getD m 0) + a *
        (full (N := N) (fun i => dec ((string r w u (k+1)).getD i.val 0)) (m+1) +
          full (N := N) (fun i => dec ((string r w u (k+1)).getD i.val 0)) (m-1)) - _)| ≤ _
      rw [fullP (k+1) (m+1) (by omega), fullP (k+1) (m-1) (by omega)]
      refine le_trans (le_of_eq ?_) R2
      congr 1
      ring)
    (fun k _ i => by
      obtain ⟨m, m0, m1⟩ := i
      have t := step_sharp data U hU (m * h) (((k+1 : ℕ):ℝ) * dt) dt h a hdt h0
      show |_ - (2 * (1 - a) * U (m * h) (((k+1 : ℕ):ℝ) * dt) + a *
        (full (N := N) (fun i => U (i.val * h) (((k+1 : ℕ):ℝ) * dt)) (m+1) +
          full (N := N) (fun i => U (i.val * h) (((k+1 : ℕ):ℝ) * dt)) (m-1)) - _)| ≤ _
      rw [fullU _ (m+1) (by omega), fullU _ (m-1) (by omega), (near m m0).1, (near m m0).2]
      dsimp only
      rw [show ((k+2 : ℕ):ℝ) * dt = ((k+1 : ℕ):ℝ) * dt + dt by push_cast; ring]
      have e : (k:ℝ) * dt = ((k+1 : ℕ):ℝ) * dt - dt := by push_cast; ring
      rw [e]
      exact t) (by
        refine le_trans (le_of_eq ?_) hE
        ring)
  have AE : 0 < A + E := by
    have : ε0 ≤ E ∨ K = 0 := by
      rcases Nat.eq_zero_or_pos K with z | z
      · exact Or.inr z
      · left
        have k1 : (1:ℝ) ≤ K := by exact_mod_cast z
        have : 0 ≤ (K:ℝ) * (K-1) / 2 * sharpStep c dt h a F2 F4 G2 G4 := by
          have : 0 ≤ (K:ℝ) - 1 := by linarith
          positivity
        have : 0 ≤ (K:ℝ) * (2 * ε0 + ω + sharpStart c dt h a F2 F4 G3) := by positivity
        linarith
    rcases this with z | z
    · linarith
    · subst z
      simp at hE
      linarith
  have Ep : 0 ≤ E + 25 * K * (K+1) * (A + E) / 2^53 := by
    have h1 := main 0 (Nat.zero_le _) ⟨1, by omega, by omega⟩
    exact (abs_nonneg _).trans h1.2
  intro k hk
  refine ⟨(sizes k).1, fun m hm => ?_⟩
  by_cases q : 0 < m ∧ m < N
  · exact main k hk ⟨m, q⟩
  · rcases Nat.eq_zero_or_pos m with e | e
    · rw [e, (endsP k).1.2, (endsU _).1, sub_self, abs_zero]
      exact ⟨(endsP k).1.1, Ep⟩
    · rw [show m = N by omega, (endsP k).2.2, (endsU _).2, sub_self, abs_zero]
      exact ⟨(endsP k).2.1, Ep⟩

/-- At the largest timestep, with the exact stored value 1, one step has no method error. -/
theorem sharpStep_limit (c dt h F2 F4 G2 G4 : ℝ) (e : c * dt = h) : sharpStep c dt h 1 F2 F4 G2 G4 = 0 := by
  simp [sharpStep, e]

/-- For the first step only the starting velocity is left. -/
theorem sharpStart_limit (c dt h F2 F4 G3 : ℝ) (e : c * dt = h) :
    sharpStart c dt h 1 F2 F4 G3 = h^3 * G3/6 := by
  simp [sharpStart, e]

end FluxWitnessP9b
