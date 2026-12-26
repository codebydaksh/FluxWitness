import TwoAngles
import WaveError

/-! A general error theorem for schemes with two time levels, `u (k+2) = S (u (k+1)) - u k`.

`S` is any linear map on functions on any set of points. The only thing asked of `S` is `Tame`: the response to
one push grows at most like the number of steps. This is the counterpart of Phase 6 for equations of second
order in time. -/

set_option autoImplicit false

namespace FluxWitnessP9b
open Finset
open FluxWitnessP2 (dec Fin64)

variable {ι : Type*}

/-- The response after `k` further steps. -/
noncomputable def respond (S : Module.End ℝ (ι → ℝ)) : ℕ → Module.End ℝ (ι → ℝ)
  | 0 => 1
  | 1 => S
  | k+2 => S * respond S (k+1) - respond S k

/-- The response to values of size at most `B` is at most `(k+1) B`. -/
def Tame (S : Module.End ℝ (ι → ℝ)) : Prop :=
  ∀ (k : ℕ) (v : ι → ℝ) (B : ℝ), (∀ i, |v i| ≤ B) → ∀ i, |respond S k v i| ≤ (k+1) * B

theorem respond_comm (S : Module.End ℝ (ι → ℝ)) (k : ℕ) : respond S k * S = S * respond S k := by
  have key : ∀ k, respond S k * S = S * respond S k ∧ respond S (k+1) * S = S * respond S (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨by simp [respond], rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show (S * respond S (k+1) - respond S k) * S = S * (S * respond S (k+1) - respond S k)
      rw [sub_mul, mul_sub, mul_assoc, ih.1, ih.2]
  exact (key k).1

/-- **Stability with errors in every step.** -/
theorem leapfrog_stable (S : Module.End ℝ (ι → ℝ)) (hS : Tame S) (e f : ℕ → ι → ℝ) (E0 E1 F : ℝ) (K : ℕ)
    (step : ∀ k, k < K → ∀ i, e (k+2) i = S (e (k+1)) i - e k i + f k i)
    (h0 : ∀ i, |e 0 i| ≤ E0) (h1 : ∀ i, |e 1 i| ≤ E1) (hf : ∀ k, k < K → ∀ i, |f k i| ≤ F) (i : ι) :
    |e (K+1) i| ≤ (K+1) * E1 + K * E0 + K * (K+1) / 2 * F := by
  have st (k : ℕ) (hk : k < K) : e (k+2) = S (e (k+1)) - e k + f k := funext fun i => step k hk i
  have move (n k : ℕ) (hk : k < K) : respond S (n+1) (e (k+2)) - respond S n (e (k+1)) =
      respond S (n+2) (e (k+1)) - respond S (n+1) (e k) + respond S (n+1) (f k) := by
    rw [st k hk, map_add, map_sub]
    have e1 : respond S (n+1) (S (e (k+1))) = S (respond S (n+1) (e (k+1))) := by
      have := congrArg (fun A : Module.End ℝ (ι → ℝ) => A (e (k+1))) (respond_comm S (n+1))
      simpa [Module.End.mul_apply] using this
    have e2 : respond S (n+2) (e (k+1)) = S (respond S (n+1) (e (k+1))) - respond S n (e (k+1)) := rfl
    rw [e1, e2]
    abel
  have all : ∀ n, n < K → ∃ r : ι → ℝ, (∀ i, |r i| ≤ (n+1) * (n+2) / 2 * F) ∧
      e (K+1) = respond S (n+1) (e (K-n)) - respond S n (e (K-n-1)) + r := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨f (K-1), fun i => ?_, ?_⟩
      · have := hf (K-1) (by omega) i
        push_cast
        linarith
      · have h := st (K-1) (by omega)
        rw [show K - 1 + 2 = K + 1 by omega, show K - 1 + 1 = K by omega] at h
        exact h
    | succ n ih =>
      intro hn
      obtain ⟨r, r1, r2⟩ := ih (by omega)
      refine ⟨r + respond S (n+1) (f (K-n-2)), fun i => ?_, ?_⟩
      · have b := hS (n+1) _ F (hf (K-n-2) (by omega)) i
        refine (abs_add_le _ _).trans ((add_le_add (r1 i) b).trans (le_of_eq ?_))
        push_cast
        ring
      · have h := move n (K-n-2) (by omega)
        rw [show K - n - 2 + 2 = K - n by omega, show K - n - 2 + 1 = K - n - 1 by omega] at h
        rw [r2, h, show K - (n+1) = K - n - 1 by omega, show K - n - 1 - 1 = K - n - 2 by omega]
        abel
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simpa using h1 i
  obtain ⟨r, r1, r2⟩ := all (K-1) (by omega)
  have hr := r1 i
  have kc : ((K-1 : ℕ):ℝ) + 1 = K := by
    have : K - 1 + 1 = K := by omega
    exact_mod_cast this
  rw [show K - (K-1) = 1 by omega, show K - 1 + 1 = K by omega] at r2
  have b1 := hS K _ E1 h1 i
  have b0 := hS (K-1) _ E0 h0 i
  rw [kc] at b0 hr
  rw [show ((K-1 : ℕ):ℝ) + 2 = K + 1 by linarith] at hr
  rw [r2]
  exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add b1 b0)) hr)

/-- **Total error of a floating-point program with two time levels.**

`P k` holds the stored numbers after `k` steps and `W k` the exact solution at the points. One step of the program
adds a rounding error of at most `c M / 2⁵³` when all stored values are at most `M`. One step of the exact
solution has a method error of at most `τ`. The first step has an error of at most `E1`. -/
theorem leapfrog_error (S : Module.End ℝ (ι → ℝ)) (hS : Tame S) (P : ℕ → ι → Float) (W : ℕ → ι → ℝ)
    (K : ℕ) (c ε0 E1 τ A E : ℝ) (c0 : 0 ≤ c) (hc : c * K * (K+1) ≤ 2^53) (hε : 0 ≤ ε0) (hE1 : 0 ≤ E1)
    (hτ : 0 ≤ τ) (hA : 1/2^100 ≤ A) (hAE : A + E ≤ 2^99) (size : ∀ k, k ≤ K → ∀ i, |W k i| ≤ A)
    (start : ∀ i, Fin64 (P 0 i) ∧ |dec (P 0 i) - W 0 i| ≤ ε0)
    (first : 1 ≤ K → ∀ M, 1/2^100 ≤ M → M ≤ 2^100 → A ≤ M → (∀ i, Fin64 (P 0 i) ∧ |dec (P 0 i)| ≤ M) →
      ∀ i, Fin64 (P 1 i) ∧ |dec (P 1 i) - W 1 i| ≤ E1 + c * (1/2^53 * M))
    (round : ∀ k, k + 2 ≤ K → ∀ M, 1/2^100 ≤ M → M ≤ 2^100 → (∀ i, Fin64 (P k i) ∧ |dec (P k i)| ≤ M) →
      (∀ i, Fin64 (P (k+1) i) ∧ |dec (P (k+1) i)| ≤ M) → ∀ i, Fin64 (P (k+2) i) ∧
        |dec (P (k+2) i) - (S (fun j => dec (P (k+1) j)) i - dec (P k i))| ≤ c * (1/2^53 * M))
    (method : ∀ k, k + 2 ≤ K → ∀ i, |W (k+2) i - (S (W (k+1)) i - W k i)| ≤ τ)
    (hE : ε0 + K * (ε0 + E1) + K * (K - 1) / 2 * τ ≤ E) :
    ∀ k, k ≤ K → ∀ i, Fin64 (P k i) ∧ |dec (P k i) - W k i| ≤ E + c * K * (K+1) * (A + E) / 2^53 := by
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have K0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have grow (k : ℕ) (hk : k + 1 ≤ K) : ((k:ℝ)+1) * E1 + k * ε0 + k * (k+1) / 2 * τ ≤ E := by
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have k1 : (k:ℝ) + 1 ≤ K := by exact_mod_cast hk
    have b1 := mul_le_mul_of_nonneg_right k1 hE1
    have b2 := mul_le_mul_of_nonneg_right (by linarith : (k:ℝ) ≤ K) hε
    have b3 : (k:ℝ) * (k+1) ≤ K * (K-1) := by nlinarith
    have b4 := mul_le_mul_of_nonneg_right b3 hτ
    linarith
  have E0 : ε0 ≤ E := by
    rcases Nat.eq_zero_or_pos K with hz | hz
    · subst hz
      simpa using hE
    · have k1 : (1:ℝ) ≤ K := by exact_mod_cast hz
      have : 0 ≤ (K:ℝ) * (K-1) / 2 * τ := by
        have : 0 ≤ (K:ℝ) - 1 := by linarith
        positivity
      have : 0 ≤ (K:ℝ) * (ε0 + E1) := by positivity
      linarith
  obtain ⟨r, hr⟩ : ∃ r, r = c * K * (K+1) * (A + E) / 2^53 := ⟨_, rfl⟩
  rw [← hr]
  have AE : 0 < A + E := by linarith
  have r0 : 0 ≤ r := by rw [hr]; positivity
  have r1 : r ≤ A + E := by
    rw [hr, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * (A + E) := ⟨_, rfl⟩
  have M0 : 1/2^100 ≤ M := by linarith
  have M1 : M ≤ 2^100 := by
    rw [hM]
    calc 2 * (A + E) ≤ 2 * 2^99 := by linarith
      _ = 2^100 := by norm_num
  have M00 : 0 ≤ M := by linarith
  have AM : A ≤ M := by linarith
  have fits (k : ℕ) (hk : k ≤ K) (h : ∀ i, Fin64 (P k i) ∧ |dec (P k i) - W k i| ≤ E + r) (i : ι) :
      Fin64 (P k i) ∧ |dec (P k i)| ≤ M := by
    refine ⟨(h i).1, ?_⟩
    have h1 := size k hk i
    have h2 := abs_sub_abs_le_abs_sub (dec (P k i)) (W k i)
    have h3 := (h i).2
    linarith
  have hc1 (k : ℕ) (hk : k + 1 ≤ K) :
      ((k:ℝ)+1) * (c * (1/2^53 * M)) + k * (k+1) / 2 * (c * (1/2^53 * M)) ≤ r := by
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have k1 : (k:ℝ) + 1 ≤ K := by exact_mod_cast hk
    have e : ((k:ℝ)+1) * (c * (1/2^53 * M)) + k * (k+1) / 2 * (c * (1/2^53 * M)) =
        c * (((k:ℝ)+1) * (k+2)) * (A + E) / 2^53 := by
      rw [hM]
      ring
    rw [e, hr]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ AE.le
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ c0
    nlinarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk i
    have base := fits 0 (Nat.zero_le _) (fun i => ⟨(start i).1, by linarith [(start i).2]⟩)
    rcases k with _ | _ | k
    · exact ⟨(start i).1, by linarith [(start i).2]⟩
    · have q := first hk M M0 M1 AM base i
      have g := grow 0 (by omega)
      have h := hc1 0 (by omega)
      simp only [Nat.cast_zero] at g h
      exact ⟨q.1, q.2.trans (by linarith)⟩
    · have good (j : ℕ) (hj : j < k + 2) := fits j (by omega) (ih j hj (by omega))
      have st := leapfrog_stable S hS (fun k i => dec (P k i) - W k i)
        (fun j i => (dec (P (j+2) i) - (S (fun j' => dec (P (j+1) j')) i - dec (P j i))) -
          (W (j+2) i - (S (W (j+1)) i - W j i))) ε0 (E1 + c * (1/2^53 * M)) (τ + c * (1/2^53 * M)) (k+1)
        (fun j _ i => by
          have e : S (fun i => dec (P (j+1) i) - W (j+1) i) i =
              S (fun j' => dec (P (j+1) j')) i - S (W (j+1)) i := by
            rw [show (fun i => dec (P (j+1) i) - W (j+1) i) = (fun j' => dec (P (j+1) j')) - W (j+1)
              from rfl, map_sub]
            rfl
          rw [e]
          ring)
        (fun i => (start i).2) (fun i => (first (by omega) M M0 M1 AM base i).2)
        (fun j hj i => by
          have q := (round j (by omega) M M0 M1 (good j (by omega)) (good (j+1) (by omega)) i).2
          have t := method j (by omega) i
          exact (abs_sub _ _).trans (by linarith)) i
      have g := grow (k+1) (by omega)
      have h := hc1 (k+1) (by omega)
      refine ⟨(round k hk M M0 M1 (good k (by omega)) (good (k+1) (by omega)) i).1, st.trans ?_⟩
      linarith

end FluxWitnessP9b
