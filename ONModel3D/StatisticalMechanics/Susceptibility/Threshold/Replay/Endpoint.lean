module

public meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Kernel
public meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Limit

/-! Identify the expanded real infimum in the torus action.
In this particular equality the elaborated coupling has already been
reduced past the definition of the free threshold. -/

public meta section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

open Lean

private def expanded (b e : Expr) : Option Expr := do
  let .app (.proj `Neg 0 (.const `Real.instNeg _)) x := e | none
  guard (x.isAppOf `SupSet.sSup)
  guard (x.getUsedConstants.contains `QFTModel.ONModel3D.IsFreeBoundaryState)
  return mkApp (mkConst (parameter ++ `value)) b

def adjust (decl : Name) (b e : Expr) : Option Expr :=
  window decl b e <|> limit decl b e <|> expanded b e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
