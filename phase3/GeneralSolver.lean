/- The Heun heat solver for any grid size, any diffusivity and any sequence of timesteps.
   Same expression tree as phase2/HeatSolver.lean, with the diffusivity `d` as an argument.
   Needs only Lean 4.35 (no Mathlib). -/
namespace FluxWitnessP3

def euler (d l c r dt dx2 : Float) : Float := c + dt * (d * ((r - 2.0 * c + l) / dx2))

def stage (d : Float) (u : Array Float) (dt dx2 : Float) : Array Float :=
  Array.ofFn (n := u.size) fun i =>
    let at' (j : Nat) := u.getD j 0
    euler d (at' (i.val - 1)) (at' i.val) (at' (min (i.val + 1) (u.size - 1))) dt dx2

/-- One Heun step. `dx2` is the stored squared spacing. -/
def heun (d dt dx2 : Float) (u : Array Float) : Array Float :=
  let t := stage d (stage d u dt dx2) dt dx2
  Array.ofFn (n := u.size) fun i => 0.5 * u.getD i.val 0 + 0.5 * t.getD i.val 0

/-- `K` steps with timesteps `dt 0, dt 1, …`. -/
def run (d dx2 : Float) (dt : Nat → Float) : Nat → Array Float → Array Float
  | 0, u => u
  | k+1, u => heun d (dt k) dx2 (run d dx2 dt k u)

end FluxWitnessP3
