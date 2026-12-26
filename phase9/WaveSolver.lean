/- Solver for the wave equation `u_tt = c² u_xx`: a string with fixed ends. Needs only Lean 4.35 (no Mathlib). -/
namespace FluxWitnessP9

/-- One inner point. `r` is the stored `(c dt / dx)²`, `p` the value one step earlier. -/
def stringCell (r p u l e : Float) : Float := 2.0 * u - p + r * ((l - u) + (e - u))

/-- One inner point in the first step. `w` is the stored `dt * velocity`. -/
def firstCell (r w u l e : Float) : Float := u + w + 0.5 * (r * ((l - u) + (e - u)))

/-- Applies `f` at every inner point. The two ends stay 0. -/
def inner (n : Nat) (f : Nat → Float) : Array Float :=
  Array.ofFn (n := n) fun i => if i.val = 0 ∨ i.val + 1 = n then 0 else f i.val

def firstStep (r : Float) (w u : Array Float) : Array Float :=
  inner u.size fun i =>
    firstCell r (w.getD i 0) (u.getD i 0) (u.getD (i-1) 0) (u.getD (i+1) 0)

def nextStep (r : Float) (p u : Array Float) : Array Float :=
  inner u.size fun i =>
    stringCell r (p.getD i 0) (u.getD i 0) (u.getD (i-1) 0) (u.getD (i+1) 0)

/-- Two neighbouring time levels, `k` and `k + 1`. -/
def levels (r : Float) (w u : Array Float) : Nat → Array Float × Array Float
  | 0 => (u, firstStep r w u)
  | k+1 => let s := levels r w u k; (s.2, nextStep r s.1 s.2)

/-- **The program**: the string after `k` steps. -/
def string (r : Float) (w u : Array Float) (k : Nat) : Array Float := (levels r w u k).1

end FluxWitnessP9
