module

public meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Endpoint

/-! Endpoint membership can also be proved by weakening a strict
inequality. In the singleton auxiliary interval both endpoints coincide. -/

public meta section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

open Lean

private def weakHalf (b e : Expr) : Option Expr := do
  guard (e.isAppOfArity `LT.lt.le 5 && e.appArg!.isAppOfArity `half_lt_self 7)
  let p := e.appArg!.appArg!
  guard (p.isConstOf `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.betaChi_pos)
  return mkApp3 (mkConst `le_refl [.zero]) (mkConst `Real) (mkConst `Real.instPreorder)
    (mkApp (mkConst (parameter ++ `value)) b)

def left (decl : Name) (b e : Expr) : Option Expr :=
  weakHalf b e <|> adjust decl b e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
