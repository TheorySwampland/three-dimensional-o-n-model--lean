module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Band.Parameter
public meta import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay.Window

/-! A sequence of temperatures in the collapsed interval is constant.
The comparison of charge ratios therefore uses no subcritical mass estimate. -/

namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay

open Filter
open scoped Topology

public theorem fixed_limit (b : Band.Temperature) (t : ℕ → ℝ)
    (ht : ∀ n, t n ∈ Set.Icc b.value b.value) :
    Tendsto t atTop (𝓝[≤] b.value) := by
  have he : t = fun _ => b.value := funext fun n => le_antisymm (ht n).2 (ht n).1
  rw [he]
  exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => le_rfl⟩

public meta section
open Lean

private def thermal : Name :=
  `QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

private def source : Name := thermal ++ `Length.tendsto_betaChi

/-- The old argument passes through `in_band`, forgetting the lower
endpoint. Recover the stronger premise before making this call. -/
private def replaceLimit (b : Expr) (e : Expr) : Option Expr := do
  guard (e.isAppOfArity source 6)
  let args := e.getAppArgs
  let .lam n t p bi := args[3]! | none
  guard (p.isAppOfArity (thermal ++ `Length.in_band) 2)
  return mkApp3 (mkConst ``fixed_limit) b args[1]! (.lam n t p.appArg! bi)

/-- If the weakened premise is the value of a local binding, substitute
that binding before recovering the closed-interval input. -/
def limit (decl : Name) (b e : Expr) : Option Expr := do
  if e.isAppOfArity source 6 then
    return (← replaceLimit b e).replace (window decl b)
  let .letE _ _ v@(.lam _ _ p _) body _ := e | none
  guard (p.isAppOfArity (thermal ++ `Length.in_band) 2)
  guard (body.getUsedConstants.contains source)
  return ((body.instantiate1 v).replace (replaceLimit b)).replace (window decl b)

end
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Replay
