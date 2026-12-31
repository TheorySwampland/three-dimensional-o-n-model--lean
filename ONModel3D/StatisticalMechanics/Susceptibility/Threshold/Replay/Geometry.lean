module

public meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Left

/-! The half in the reflection formula for the interaction energy is a
physical coefficient. It is retained when the auxiliary interval closes.
The endpoint in some continuity proofs occurs as a real infimum. -/

public meta section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
open Lean

def geometry (decl : Name) (b e : Expr) : Option Expr := do
  guard e.isApp
  if e.isAppOf `InfSet.sInf && e.getUsedConstants.contains `QFTModel.ONModel3D.IsFreeBoundaryState then
    return mkApp (mkConst (parameter ++ `value)) b
  if e.isAppOfArity `HDiv.hDiv 6 &&
      (`QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress).isPrefixOf
        (privateToUserName decl) then
    none
  else left decl b e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
