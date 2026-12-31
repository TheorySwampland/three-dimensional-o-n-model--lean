module

public meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Geometry

/-! In the slab and its plane reconstruction each boundary bond appears
twice. Its coupling is half of the physical coupling, independently of
the two endpoints of the auxiliary temperature interval. -/

public meta section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

open Lean

def slab (decl : Name) (b e : Expr) : Option Expr := do
  guard e.isApp
  if e.isAppOfArity `HDiv.hDiv 6 then
    let p := `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
    let n := privateToUserName decl
    guard (!((p ++ `Scaling.Equator.Loop.Time).isPrefixOf n ||
        (p ++ `Recovery.Plane).isPrefixOf n))
  geometry decl b e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
