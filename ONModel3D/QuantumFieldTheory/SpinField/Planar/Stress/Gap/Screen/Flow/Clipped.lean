module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Both
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-!
# Bounded wall tests for the reflected current
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Construction

/-- One clipping threshold for all large scales and all three axial tests. -/
def Clipped (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ B : ℝ, 0 < B ∧
    (∀ᶠ r : ℕ in atTop, ∀ i, prediction (J r i) (64*r) ≤ B) ∧
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 < D ∧ ∀ᶠ r : ℕ in atTop, ∀ i,
      ∃ Y : Observable, IsBoundedObservable Y ∧ DependsOn Y (box (6*r) : Set Site) ∧
        (∀ σ, |Y σ| ≤ D) ∧ (∫ σ, |Y σ|^2 ∂ν.toMeasure) ≤ B ∧
        ∀ h : ℕ, 128*r ≤ h → Shell.mirror ν (J r i - Y) h ≤ ε


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
