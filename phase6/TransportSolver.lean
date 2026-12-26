/- Upwind solver for the transport equation u_t + a u_x = 0 with a ≥ 0, on a periodic grid.
   `c` is the stored Courant number a dt / dx of a step. Needs only Lean 4.35 (no Mathlib). -/
namespace FluxWitnessP6

/-- New value of a cell with value `u` and left neighbour `l`. -/
def upwind (c u l : Float) : Float := u - c * (u - l)

/-- One step. Cell 0 takes its left neighbour from the last cell. -/
def transportStep (c : Float) (u : Array Float) : Array Float :=
  Array.ofFn (n := u.size) fun i =>
    upwind c (u.getD i.val 0) (u.getD ((i.val + u.size - 1) % u.size) 0)

/-- `K` steps with Courant numbers `c 0, c 1, …`. -/
def transportRun (c : Nat → Float) : Nat → Array Float → Array Float
  | 0, u => u
  | k+1, u => transportStep (c k) (transportRun c k u)

end FluxWitnessP6
