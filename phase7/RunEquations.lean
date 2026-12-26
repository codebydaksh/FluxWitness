import EquationSolvers
/-! Runs the Phase 7 solvers on numbers from standard input. Used only for measurements.
First line: 1 = line, 2 = plane, 3 = Burgers. The same weights are used in every step. -/
open FluxWitnessP7

partial def readAll (h : IO.FS.Stream) (acc : Array Nat) : IO (Array Nat) := do
  let line ← h.getLine
  if line.isEmpty then return acc else readAll h (acc.push line.trimAscii.toNat!)

def main : IO Unit := do
  let v ← readAll (← IO.getStdin) #[]
  let block (start n : Nat) : Array Float :=
    Array.ofFn (n := n) fun i => Float.ofBits v[start + i.val]!.toUInt64
  let out ← match v[0]! with
    | 1 =>
      let n := v[1]!
      let w : Weights := ⟨block 3 n, block (3+n) n, block (3+2*n) n, block (3+3*n) n⟩
      pure (steps (fun _ => lineStep w) v[2]! (block (3+4*n) n))
    | 2 =>
      let a := v[1]!
      let b := v[2]!
      let w := block 4 2
      pure (steps (fun _ => planeStep a b (w.getD 0 0) (w.getD 1 0)) v[3]! (block 6 (a*b)))
    | _ =>
      let n := v[1]!
      let w := block 3 1
      pure (steps (fun _ => burgersStep (w.getD 0 0)) v[2]! (block 4 n))
  for x in out do IO.println x.toBits
