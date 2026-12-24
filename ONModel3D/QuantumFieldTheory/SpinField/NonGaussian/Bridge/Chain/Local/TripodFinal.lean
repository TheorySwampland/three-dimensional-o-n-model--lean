module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodProduct
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Final
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Blow

/-! The constant of one mark along a joint limit. Two legs at one double have the product form with one positive constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}


theorem settled (W : World ν η U v) : Settled ν U v := ⟨fun _ ht => lawful_timed W ht,fun _ _ => lawful_mirrored W⟩

/-- One constant for all tripods along a joint limit. -/
theorem exists_fork (W : World ν η U v) : ∃ α : ℝ, 0 < α ∧ Forked ν U v α := by
  obtain ⟨α,hα,h⟩ := one_constant W (settled W)
  exact ⟨α,hα,fun p q x h₁ h₂ h₃ => tripod_formula W h h₁ h₂ h₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
