import TransportSolver
/-! Runs the transport solver on numbers given as bit patterns on standard input:
cells, steps, the Courant numbers, then the starting values. Used only for measurements. -/
open FluxWitnessP6

partial def readAll (h : IO.FS.Stream) (acc : Array Nat) : IO (Array Nat) := do
  let line ← h.getLine
  if line.isEmpty then return acc else readAll h (acc.push line.trimAscii.toNat!)

def main : IO Unit := do
  let v ← readAll (← IO.getStdin) #[]
  let n := v[0]!
  let steps := v[1]!
  let f (i : Nat) : Float := Float.ofBits v[i]!.toUInt64
  let cs := Array.ofFn (n := steps) fun i => f (2 + i.val)
  let u := Array.ofFn (n := n) fun i => f (2 + steps + i.val)
  for x in transportRun (fun k => cs.getD k 0) steps u do IO.println x.toBits
