import Formula

/-! Reads a formula from a Lean function on `Float`. `formula% f` is the tree of `f`, and Lean checks
by `rfl` that the tree is the same program. -/

set_option autoImplicit false

namespace FluxWitnessP7
open Lean Meta Elab Term

/-- Turns the body of a program into a tree. Other definitions in it are unfolded. -/
partial def readBody (vars : Array Expr) (e : Expr) : MetaM Expr := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  let index (x : Expr) : Option Nat := vars.findIdx? (· == x)
  if let some i := index e then
    return mkApp (mkConst ``Formula.var) (mkNatLit i)
  let two (c : Name) (a b : Expr) : MetaM Expr := do
    return mkApp2 (mkConst c) (← readBody vars a) (← readBody vars b)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => two ``Formula.add a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) => two ``Formula.sub a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) => two ``Formula.mul a b
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    let some i := index b | throwError "division is only supported by an input, not by{indentExpr b}"
    return mkApp2 (mkConst ``Formula.div) (← readBody vars a) (mkNatLit i)
  | (``OfScientific.ofScientific, #[_, _, m, _, k]) =>
    let some m := m.nat? <|> m.rawNatLit? | throwError "cannot read the number{indentExpr e}"
    let some k := k.nat? <|> k.rawNatLit? | throwError "cannot read the number{indentExpr e}"
    let r ← mkAppM ``mkRat #[mkIntLit m, mkNatLit (10^k)]
    return mkApp2 (mkConst ``Formula.lit) e r
  | _ =>
    let some e' ← unfoldDefinition? e | throwError "cannot read{indentExpr e}"
    readBody vars e'

/-- `formula% f` for a function `f : Float → … → Float`. Inputs are numbered from 0. -/
elab "formula% " f:term : term => do
  let f ← elabTerm f none
  synthesizeSyntheticMVarsNoPostponing
  let f ← instantiateMVars f
  forallTelescopeReducing (← inferType f) fun vars _ => readBody vars (mkAppN f vars)

end FluxWitnessP7
