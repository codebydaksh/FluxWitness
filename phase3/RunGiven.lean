import GeneralSolver
/-! Runs the general solver on numbers given as bit patterns on standard input:
cells, steps, diffusivity, squared spacing, then the timesteps, then the starting values.
Used only for measurements (see `measure_waves.py`). -/
open FluxWitnessP3

partial def readAll (h : IO.FS.Stream) (acc : Array Nat) : IO (Array Nat) := do
  let line ← h.getLine
  if line.isEmpty then return acc else readAll h (acc.push line.trimAscii.toNat!)

def main : IO Unit := do
  let v ← readAll (← IO.getStdin) #[]
  let n := v[0]!
  let steps := v[1]!
  let f (i : Nat) : Float := Float.ofBits v[i]!.toUInt64
  let ts := Array.ofFn (n := steps) fun i => f (4 + i.val)
  let u := Array.ofFn (n := n) fun i => f (4 + steps + i.val)
  for x in run (f 2) (f 3) (fun k => ts.getD k 0) steps u do IO.println x.toBits
