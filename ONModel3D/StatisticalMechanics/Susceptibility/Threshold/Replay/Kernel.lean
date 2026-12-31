module

public meta import Lean

/-! Reuse of endpoint proofs at a variable temperature.

For a fixed list of conclusions, collect the part of the proof depending on
the endpoint. A theorem with unchanged type can be used as it stands. In a
definition the body matters as well. Treat a structure and its constructor
as a single declaration. The new argument is a point of the closed interval.
Every resulting declaration, including the auxiliary structures, is submitted
to Lean's kernel. No bridge from an endpoint theorem to a different type is
assumed. The few genuinely temperature-specific inputs have separate proofs. -/

public meta section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

open Lean

def shift (n : Name) : Name :=
  `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Shift ++ n

def parameter : Name :=
  `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Temperature

private def endpoint : Name :=
  `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.betaChi

/-- The numerical and boundary inputs, each proved on the full interval. -/
def inputs : NameMap Name :=
  let p := `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  [ (endpoint, parameter ++ `value),
    (p ++ `betaChi_pos, parameter ++ `pos),
    (p ++ `betaChi_le_critical, parameter ++ `le_critical),
    (p ++ `betaChi_bounds, parameter ++ `bounds),
    (p ++ `state_at_chi, parameter ++ `state) ].foldl
      (fun m (n, n') => m.insert n n') {}

structure Plan where
  seen : NameSet := {}
  lifted : NameMap Name := inputs
  order : Array Name := #[]

abbrev Adjust := Name → Expr → Expr → Option Expr

private def localDecl (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  return (`ONModel3D).isPrefixOf env.header.moduleNames[i.toNat]!

private def group (info : ConstantInfo) : List Name :=
  match info with
  | .inductInfo iv => iv.name :: (iv.name ++ `rec) :: iv.ctors
  | _ => [info.name]

private def collectType (env : Environment) (info : ConstantInfo) : Array Name := Id.run do
  let mut names := info.type.getUsedConstants
  if let .inductInfo iv := info then
    for ctor in iv.ctors do
      if let some c := env.find? ctor then names := names ++ c.type.getUsedConstants
  return names

/-- Stop at a previously generalized declaration. Otherwise process the
type first, then the body if a new proof or a new definition is needed. -/
private partial def visit (env : Environment) (adjust : Adjust) (b : Expr)
    (n : Name) : StateT Plan CoreM Unit := do
  if (← get).seen.contains n || (← get).lifted.contains n || !localDecl env n then return
  let some info := env.find? n | throwError "Missing local declaration {n}"
  match info with
  | .ctorInfo c => return ← visit env adjust b c.induct
  | .recInfo r => return ← visit env adjust b r.all.head!
  | _ => pure ()
  let grp := group info
  modify fun s => {s with seen := grp.foldl (fun a k => a.insert k) s.seen}
  if env.contains (shift n) then
    modify fun s => {s with lifted := grp.foldl (fun a k => a.insert k (shift k)) s.lifted}
    return
  let tys := collectType env info
  for k in tys do visit env adjust b k
  let needed := tys.any (← get).lifted.contains
  if info.isTheorem && !needed then return
  let val := (info.value? (allowOpaque := true)).map fun v => v.replace (adjust n b)
  let deps := (val.map Expr.getUsedConstants).getD #[]
  for k in deps do visit env adjust b k
  if !needed && !deps.any (← get).lifted.contains && !val.any Expr.hasFVar then return
  modify fun s => {s with
    lifted := grp.foldl (fun a k => a.insert k (shift k)) s.lifted
    order := s.order.push n}

private partial def insertAt (lifted : NameMap Name) (b e : Expr) : Expr :=
  e.replace fun
    | .const n us => (lifted.find? n).map fun k => mkApp (mkConst k us) b
    | .proj n i x => (lifted.find? n).map fun k => .proj k i (insertAt lifted b x)
    | _ => none

private def translate (env : Environment) (plan : Plan) (adjust : Adjust) (b : Expr)
    (n : Name) : CoreM Declaration := do
  let some info := env.find? n | throwError "Unknown source {n}"
  let tr := fun (e : Expr) => (insertAt plan.lifted b (e.replace (adjust n b))).abstract #[b]
  let ty := fun e => mkForall `b .default (mkConst parameter) (tr e)
  let val := fun e => mkLambda `b .default (mkConst parameter) (tr e)
  let target := shift n
  let type := ty info.type
  match info with
  | .thmInfo t =>
    return .thmDecl {t with name := target, type, value := val t.value, all := [target]}
  | .defnInfo d =>
    unless d.safety == .safe do throwError "Unexpected definition {n}"
    return .defnDecl {d with name := target, type, value := val d.value, all := [target]}
  | .inductInfo i =>
    unless i.all == [n] && !i.isNested && !i.isUnsafe do throwError "Unsupported family {n}"
    let cs ← i.ctors.mapM fun c => do
      let some ci := env.find? c | throwError "Missing constructor {c}"
      return {name := shift c, type := ty ci.type : Constructor}
    return .inductDecl i.levelParams (i.numParams + 1)
      [{name := target, type, ctors := cs}] false
  | _ => throwError "Cannot generalize {n}. Import its proof or supply a separate proof."

def transport (roots : List Name) (adjust : Adjust := fun _ _ _ => none)
    (extra : List (Name × Name) := []) : CoreM Nat := do
  let env ← getEnv
  let b := mkFVar (← mkFreshFVarId)
  let lifted := extra.foldl (fun m (n,n') => m.insert n n') inputs
  let (_, plan) ← (roots.forM (visit env adjust b)).run {lifted}
  for n in plan.order do
    let decl ← translate env plan adjust b n
    addDecl decl
  for root in roots do
    unless (← getEnv).contains (shift root) do throwError "No transported declaration for {root}"
  return plan.order.size

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
