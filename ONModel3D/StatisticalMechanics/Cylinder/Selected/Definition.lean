module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
import Mathlib.Tactic

/-! Uniform bounds on the dimensions of rectangular even tori. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected

open Filter MeasureTheory
open High (Torus)
open PhaseDiagram
open QuantumFieldTheory.SpinField.Critical
open scoped Topology InnerProductSpace

variable {N L a b d : ℕ+} {β ρ m δ h ε : ℝ}

structure Size (P : ℕ) (L a b d : ℕ+) : Prop where
  ea : Even a.val
  eb : Even b.val
  ed : Even d.val
  la : L.val ≤ a.val
  lb : L.val ≤ b.val
  ld : L.val ≤ d.val
  ua : a.val ≤ P * L.val
  ub : b.val ≤ P * L.val
  ud : d.val ≤ P * L.val

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Selected
end
