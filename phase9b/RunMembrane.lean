import MembraneSolver
/-! Runs the membrane on numbers from standard input. Used only for measurements.
Input: rows, columns, number of steps, then as bits: `r`, `q`, all `v`, all `u`. -/
open FluxWitnessP9b

partial def readAll (h : IO.FS.Stream) (acc : Array Nat) : IO (Array Nat) := do
  let line ← h.getLine
  if line.isEmpty then return acc else readAll h (acc.push line.trimAscii.toNat!)

def main : IO Unit := do
  let v ← readAll (← IO.getStdin) #[]
  let a := v[0]!
  let b := v[1]!
  let block (start : Nat) : Array Float :=
    Array.ofFn (n := a * b) fun i => Float.ofBits v[start + i.val]!.toUInt64
  let num (i : Nat) := Float.ofBits v[i]!.toUInt64
  for x in membrane a b (num 3) (num 4) (block 5) (block (5 + a * b)) v[2]! do IO.println x.toBits
