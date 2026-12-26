/- Solvers for three families of equations, on periodic grids. Needs only Lean 4.35 (no Mathlib). -/
namespace FluxWitnessP7

/-- One cell of `u_t = D u_xx - a u_x - κ u + F`, all coefficients may depend on `x` and `t`.
`p` and `m` are the stored weights of the right and left neighbour, `g` the cooling, `s` the source. -/
def lineCell (p m g s u l r : Float) : Float := u + (p * (r - u) - m * (u - l)) - g * u + s

/-- Stored weights of one step, one entry per cell. -/
structure Weights where
  p : Array Float
  m : Array Float
  g : Array Float
  s : Array Float

def lineStep (w : Weights) (u : Array Float) : Array Float :=
  Array.ofFn (n := u.size) fun i =>
    lineCell (w.p.getD i.val 0) (w.m.getD i.val 0) (w.g.getD i.val 0) (w.s.getD i.val 0)
      (u.getD i.val 0) (u.getD ((i.val + u.size - 1) % u.size) 0) (u.getD ((i.val + 1) % u.size) 0)

/-- One cell of the heat equation in two dimensions. `p`, `q` are the weights in the two directions. -/
def planeCell (p q u w e s n : Float) : Float := u + (p * ((w - u) + (e - u)) + q * ((s - u) + (n - u)))

/-- `a` rows of `b` cells, stored row by row. -/
def planeStep (a b : Nat) (p q : Float) (u : Array Float) : Array Float :=
  Array.ofFn (n := u.size) fun i =>
    let row := i.val / b
    let col := i.val % b
    planeCell p q (u.getD i.val 0)
      (u.getD ((row + a - 1) % a * b + col) 0) (u.getD ((row + 1) % a * b + col) 0)
      (u.getD (row * b + (col + b - 1) % b) 0) (u.getD (row * b + (col + 1) % b) 0)

/-- One cell of Burgers' equation `u_t + u u_x = 0` for positive `u`. `c` is the stored `dt / dx`. -/
def burgersCell (c u l : Float) : Float := u - c * u * (u - l)

def burgersStep (c : Float) (u : Array Float) : Array Float :=
  Array.ofFn (n := u.size) fun i =>
    burgersCell c (u.getD i.val 0) (u.getD ((i.val + u.size - 1) % u.size) 0)

/-- `K` steps of any program. -/
def steps (P : Nat → Array Float → Array Float) : Nat → Array Float → Array Float
  | 0, u => u
  | k+1, u => P k (steps P k u)

end FluxWitnessP7
