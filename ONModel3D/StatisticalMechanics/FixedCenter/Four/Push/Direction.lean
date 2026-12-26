module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rotation.Action
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Raise.Single
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Normal.Polar

/-! The two directions of a radial lift. The negative direction changes the original angle by a half turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

def signed (neg : Bool) (z : ℂ) := if neg then -z else z

theorem norm_signed (neg : Bool) (z : ℂ) : ‖signed neg z‖ = ‖z‖ := by
  cases neg <;> simp [signed]

theorem measurable_signed (neg : Bool) : Measurable (signed neg) := by
  unfold signed
  cases neg <;> simp only [ Bool.false_eq_true, ↓reduceIte] <;> fun_prop

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end
