import GeneralSolver
/-! Runs the general solver on a chosen grid with pseudo-random starting data and uneven timesteps.
Used only for measurements (see `measure_rounding.py`). Output: bit patterns, one per line. -/
open FluxWitnessP3

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
def unit (s : UInt64) : Float := (s >>> 11).toNat.toFloat / 9007199254740992.0

def main (args : List String) : IO Unit := do
  let n := args[0]!.toNat!
  let steps := args[1]!.toNat!
  let seed := args[2]!.toNat!.toUInt64
  let d := Float.ofBits args[3]!.toNat!.toUInt64      -- diffusivity
  let width := Float.ofBits args[4]!.toNat!.toUInt64  -- interval length
  let size := Float.ofBits args[5]!.toNat!.toUInt64   -- size of the data
  let dx := width / n.toFloat
  let q := dx * dx
  let mut s := next (next seed)
  let mut u : Array Float := #[]
  for _ in [0:n] do
    s := next s
    u := u.push (size * (2.0 * unit s - 1.0))
  let mut ts : Array Float := #[]
  for _ in [0:steps] do
    s := next s
    ts := ts.push ((0.5 + 0.4999 * unit s) * q / (2.0 * d))  -- between half and all of the limit
  let out := run d q (fun k => ts.getD k 0) steps u
  IO.println q.toBits
  for x in u do IO.println x.toBits
  for x in ts do IO.println x.toBits
  for x in out do IO.println x.toBits
