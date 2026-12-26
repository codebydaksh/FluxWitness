import MembraneRun

/-! `stored_membrane_run` reads the result with a default value for missing entries. This file shows that no entry is missing. -/
namespace FluxWitnessP9c
open FluxWitnessP9b

theorem pair_size (a b : ℕ) (r q : Float) (v u : Array Float) (h : u.size = a * b) :
    ∀ k, (pair a b r q v u k).1.size = a * b ∧ (pair a b r q v u k).2.size = a * b := by
  intro k
  induction k with
  | zero => simp [pair, onGrid, h]
  | succ k ih => simp [pair, onGrid, ih]

/-- The program returns exactly 1024 numbers, for every number of steps. -/
theorem run_size (k : ℕ) : (membrane 32 32 0.5 0.5 noVelocity waveStart k).size = 1024 :=
  (pair_size 32 32 _ _ _ _ (by simp [waveStart, waveBits_size]) k).1
end FluxWitnessP9c
