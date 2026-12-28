module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Record
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume

/-! Double crossings from a prescribed set of roots to a target in each spin coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)

def Double (U B : Finset Site) {A : Finset Site} (ω : BondState A) (i : Fin 2) : Prop :=
  ∃ x ∈ U, ∃ y ∈ U, ¬ connected ω i x y ∧
    (∃ z ∈ B, connected ω i x z) ∧ (∃ z ∈ B, connected ω i y z)

def Bad (U B : Finset Site) {A : Finset Site} (ω : BondState A) : Prop :=
  ∀ i, Double U B ω i

open Classical in
def loss (Λ A U B : Finset Site) : ℝ :=
  ∑ ω : BondState A with Bad U B ω,
    ∫ σ, kernel ω σ ∂(XY.freeLaw betaChi Λ).toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
