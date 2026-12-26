import WaveSolver
/-! Runs the string on numbers from standard input. Used only for measurements.
Input: number of points, number of steps, then as bits: `r`, all `w`, all `u`. -/
open FluxWitnessP9

partial def readAll (h : IO.FS.Stream) (acc : Array Nat) : IO (Array Nat) := do
  let line ← h.getLine
  if line.isEmpty then return acc else readAll h (acc.push line.trimAscii.toNat!)

def main : IO Unit := do
  let v ← readAll (← IO.getStdin) #[]
  let n := v[0]!
  let block (start : Nat) : Array Float :=
    Array.ofFn (n := n) fun i => Float.ofBits v[start + i.val]!.toUInt64
  for x in string (Float.ofBits v[2]!.toUInt64) (block 3) (block (3+n)) v[1]! do IO.println x.toBits
