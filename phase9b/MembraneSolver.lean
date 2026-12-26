/- Solver for the wave equation in two dimensions, `u_tt = c₁² u_xx + c₂² u_yy`, on a periodic grid and at the largest
stable timestep. Needs only Lean 4.35 (no Mathlib). -/
namespace FluxWitnessP9b

/-- One cell. `r` and `q` are the stored `(c₁ dt / h₁)²` and `(c₂ dt / h₂)²`, with `r + q = 1`. `p` is the value one
step earlier. The value of the cell itself is not needed. -/
def membraneCell (r q p w e s n : Float) : Float := r * (w + e) + q * (s + n) - p

/-- One cell in the first step. `v` is the stored `dt * velocity`. -/
def startCell (r q v w e s n : Float) : Float := 0.5 * (r * (w + e) + q * (s + n)) + v

/-- Applies `f` to every cell of an `a × b` grid, stored row by row. `f` gets the value of `g` at the cell and
the values of `u` at its four neighbours. -/
def onGrid (a b : Nat) (f : Float → Float → Float → Float → Float → Float) (g u : Array Float) : Array Float :=
  Array.ofFn (n := a * b) fun i =>
    let row := i.val / b
    let col := i.val % b
    f (g.getD i.val 0) (u.getD ((row + a - 1) % a * b + col) 0) (u.getD ((row + 1) % a * b + col) 0)
      (u.getD (row * b + (col + b - 1) % b) 0) (u.getD (row * b + (col + 1) % b) 0)

/-- Two neighbouring time levels, `k` and `k + 1`. -/
def pair (a b : Nat) (r q : Float) (v u : Array Float) : Nat → Array Float × Array Float
  | 0 => (u, onGrid a b (startCell r q) v u)
  | k+1 => let s := pair a b r q v u k; (s.2, onGrid a b (membraneCell r q) s.1 s.2)

/-- **The program**: the membrane after `k` steps. -/
def membrane (a b : Nat) (r q : Float) (v u : Array Float) (k : Nat) : Array Float := (pair a b r q v u k).1

end FluxWitnessP9b
