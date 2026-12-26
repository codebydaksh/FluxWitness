import ErrorCore
import TransportSolver

/-! Rounding error and stability of one upwind step. -/

set_option autoImplicit false
set_option exponentiation.threshold 3000

namespace FluxWitnessP6
open FluxWitnessP3
open FluxWitnessP2 (dec Fin64)

/-- A stored Courant number: finite and between 0 and 1. -/
structure Courant (c : Float) : Prop where
  fin : Fin64 c
  c0 : 0 ≤ dec c
  c1 : dec c ≤ 1

/-- Left neighbour on the periodic grid. -/
def prev {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- The upwind step in exact arithmetic. -/
noncomputable def upwindExact {n : Nat} (c : ℝ) (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 - c) * v i + c * v (prev i)

/-- One cell: finite, and within `6 M / 2^53` of the exact step. -/
theorem upwind_rounding {c u l : Float} {M : ℝ} (hc : Courant c) (hu : Fin64 u) (hl : Fin64 l)
    (hM0 : 1/2^100 ≤ M) (hM1 : M ≤ 2^100) (bu : |dec u| ≤ M) (bl : |dec l| ≤ M) :
    Fin64 (upwind c u l) ∧
      |dec (upwind c u l) - ((1 - dec c) * dec u + dec c * dec l)| ≤ 6 * (1/2^53 * M) := by
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = 1/2^53 * M := ⟨_, rfl⟩
  have M0 : 0 < M := lt_of_lt_of_le (by positivity) hM0
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have small : (1:ℝ)/2^500 ≤ v/1000 := by
    rw [hv]
    have : (1:ℝ)/2^500 ≤ 1/2^53 * (1/2^100)/1000 := by norm_num
    nlinarith
  have vM : v ≤ M/1000 := by
    rw [hv]
    have : (1:ℝ)/2^53 ≤ 1/1000 := by norm_num
    nlinarith
  have cap (x : ℝ) (h : |x| ≤ 4 * M) : |x| ≤ 2^900 := by
    have : (4:ℝ) * 2^100 ≤ 2^900 := by norm_num
    linarith
  have tiny : (1:ℝ)/2^53 * v ≤ v/1000 := by
    have : (1:ℝ)/2^53 ≤ 1/1000 := by norm_num
    nlinarith
  have scale (t : ℝ) : (1:ℝ)/2^53 * (t * M) = t * v := by rw [hv]; ring
  -- the difference u - l
  have x1 : |dec u - dec l| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  obtain ⟨f1, d1⟩ := sub_ok u l hu hl (cap _ (by linarith))
  have r1 := round_le _ _ x1
  rw [scale] at r1
  change |FluxWitnessP2.R _ - _| ≤ _ at r1
  rw [← d1] at r1
  have a1 : |dec (u - l)| ≤ 2 * M + 3 * v := by
    have := abs_add_le (dec (u - l) - (dec u - dec l)) (dec u - dec l)
    rw [sub_add_cancel] at this
    linarith
  -- the product
  have x2 : |dec c * dec (u - l)| ≤ 2 * M + 3 * v := by
    rw [abs_mul, abs_of_nonneg hc.c0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc.c1).trans a1
  obtain ⟨f2, d2⟩ := mul_ok c (u - l) hc.fin f1 (cap _ (by linarith))
  have r2 := round_le _ _ x2
  rw [mul_add, scale] at r2
  change |FluxWitnessP2.R _ - _| ≤ _ at r2
  rw [← d2] at r2
  -- how far the unrounded result is from the exact step
  have near : |dec u - dec (c * (u - l)) - ((1 - dec c) * dec u + dec c * dec l)| ≤ 41/10 * v := by
    have e : dec u - dec (c * (u - l)) - ((1 - dec c) * dec u + dec c * dec l) =
        -(dec (c * (u - l)) - dec c * dec (u - l)) - dec c * (dec (u - l) - (dec u - dec l)) := by
      ring
    have h1 : |dec c * (dec (u - l) - (dec u - dec l))| ≤ 2 * v + 1/2^500 := by
      rw [abs_mul, abs_of_nonneg hc.c0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc.c1).trans r1
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    linarith
  have exact1 : |(1 - dec c) * dec u + dec c * dec l| ≤ M := by
    have h1 := abs_add_le ((1 - dec c) * dec u) (dec c * dec l)
    rw [abs_mul, abs_mul, abs_of_nonneg hc.c0, abs_of_nonneg (sub_nonneg.mpr hc.c1)] at h1
    have h2 := mul_le_mul_of_nonneg_left bu (sub_nonneg.mpr hc.c1)
    have h3 := mul_le_mul_of_nonneg_left bl hc.c0
    linarith
  have x3 : |dec u - dec (c * (u - l))| ≤ M + 41/10 * v := by
    have := abs_add_le (dec u - dec (c * (u - l)) - ((1 - dec c) * dec u + dec c * dec l))
      ((1 - dec c) * dec u + dec c * dec l)
    rw [sub_add_cancel] at this
    linarith
  obtain ⟨f3, d3⟩ := sub_ok u (c * (u - l)) hu f2 (cap _ (by linarith))
  have r3 := round_le _ _ x3
  have scale1 : (1:ℝ)/2^53 * M = v := hv.symm
  rw [mul_add, scale1] at r3
  change |FluxWitnessP2.R _ - _| ≤ _ at r3
  rw [← d3] at r3
  refine ⟨f3, ?_⟩
  have t := abs_add_le (dec (u - c * (u - l)) - (dec u - dec (c * (u - l))))
    (dec u - dec (c * (u - l)) - ((1 - dec c) * dec u + dec c * dec l))
  rw [sub_add_sub_cancel] at t
  rw [← hv]
  unfold upwind
  linarith

theorem transport_cell {n : Nat} (c : Float) (u : Array Float) (hs : u.size = n) (i : Fin n) :
    (transportStep c u).getD i.val 0 = upwind c (u.getD i.val 0) (u.getD (prev i).val 0) := by
  unfold transportStep
  rw [FluxWitnessP2.getD_ofFn _ i.val (by rw [hs]; exact i.isLt)]
  simp only [prev, hs]

/-- One step of the program, in the form the general theorem asks for. -/
theorem transport_step {n : Nat} {c : Float} (hc : Courant c) (M : ℝ) (hM0 : 1/2^100 ≤ M)
    (hM1 : M ≤ 2^100) (u : Array Float) (hs : u.size = n) (hf : AllFinite n u)
    (hu : ∀ i : Fin n, |val u i| ≤ M) :
    (transportStep c u).size = n ∧ AllFinite n (transportStep c u) ∧
      ∀ i : Fin n, |val (transportStep c u) i - upwindExact (dec c) (val u) i| ≤
        6 * (1/2^53 * M) := by
  have key (i : Fin n) := upwind_rounding hc (hf i) (hf (prev i)) hM0 hM1 (hu i) (hu (prev i))
  refine ⟨by simpa [transportStep] using hs, fun i => ?_, fun i => ?_⟩
  · rw [transport_cell c u hs]
    exact (key i).1
  · unfold val
    rw [transport_cell c u hs]
    exact (key i).2

/-- An average of two values does not enlarge distances. -/
theorem upwind_stable {n : Nat} (c : ℝ) (c0 : 0 ≤ c) (c1 : c ≤ 1) (v v' : Fin n → ℝ) (e : ℝ)
    (h : ∀ i, |v i - v' i| ≤ e) (i : Fin n) :
    |upwindExact c v i - upwindExact c v' i| ≤ 1 * e := by
  unfold upwindExact
  rw [show (1 - c) * v i + c * v (prev i) - ((1 - c) * v' i + c * v' (prev i)) =
    (1 - c) * (v i - v' i) + c * (v (prev i) - v' (prev i)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg c0, abs_of_nonneg (sub_nonneg.mpr c1)]
  have h1 := mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr c1)
  have h2 := mul_le_mul_of_nonneg_left (h (prev i)) c0
  linarith

end FluxWitnessP6
