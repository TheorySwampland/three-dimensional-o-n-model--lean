module

public meta import Lean

/-! The auxiliary interval in the contact argument can be a singleton.
Only its right endpoint enters the three tests with zero mass cutoff.
At a fixed boundary temperature these tests need no information about
the mass at any lower temperature. -/

public meta section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

open Lean

private def endpoint : Name :=
  `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.betaChi

private def temperature : Name :=
  `QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Temperature

private def aperture : Name :=
  `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture

private def isTwo (e : Expr) : Bool :=
  e.isAppOfArity `OfNat.ofNat 3 && e.appFn!.appArg!.rawNatLit? == some 2

/-- The three local proofs pick the right endpoint using the positivity
of the mass to its left. In the singleton interval, antisymmetry applied
to the very same membership proof gives that equality directly. -/
private def zeroWindow (decl : Name) (e : Expr) : Option Expr := do
  guard (e.isAppOfArity `Or.resolve_right 4)
  let name := privateToUserName decl
  guard (name == aperture ++ `Free.critical_roots ||
    name == aperture ++ `Meeting.zero_window ||
    name == aperture ++ `Saving.Forward.critical_density)
  let cmp := e.appFn!.appArg!
  guard (cmp.isAppOfArity `LE.le.eq_or_lt 5)
  let hi := cmp.appArg!
  guard (hi.isAppOfArity `And.right 3)
  let right := hi.appFn!.appArg!
  guard (right.isAppOfArity `LE.le 4 && right.appArg!.isConstOf endpoint)
  let left := mkApp2 right.appFn!.appFn! right.appArg! right.appFn!.appArg!
  let project := fun k => mkApp3 (mkConst k) left right hi.appArg!
  return mkApp2 (mkAppN (mkConst `le_antisymm [.zero]) cmp.appFn!.getAppArgs)
    (project `And.right) (project `And.left)

/-- Replace the lower endpoint of the auxiliary interval and its
positivity and order proofs. Other arithmetic is left unchanged.
The enclosing replay subsequently translates the constant names. -/
def window (decl : Name) (b : Expr) (e : Expr) : Option Expr := do
  guard e.isApp
  if e.isAppOfArity `HDiv.hDiv 6 then
    guard (e.appFn!.appArg!.isConstOf endpoint && isTwo e.appArg!)
    return mkApp (mkConst (temperature ++ `value)) b
  -- The path lower bound proves positivity of the lower endpoint by
  -- division, then divides once more to take a one-edge Fourier term.
  if e.isAppOfArity `div_pos 8 then
    let args := e.getAppArgs
    guard (args[4]!.isConstOf endpoint && isTwo args[5]!)
    return mkApp (mkConst (temperature ++ `pos)) b
  if e.isAppOfArity `half_pos 7 then
    guard (e.appFn!.appFn!.appArg!.isConstOf endpoint)
    return mkApp (mkConst (temperature ++ `pos)) b
  if e.isAppOfArity `half_le_self 7 then
    guard (e.appFn!.appFn!.appArg!.isConstOf endpoint)
    return mkApp3 (mkConst `le_refl [.zero]) (mkConst `Real) (mkConst `Real.instPreorder)
      (mkApp (mkConst (temperature ++ `value)) b)
  zeroWindow decl e

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
