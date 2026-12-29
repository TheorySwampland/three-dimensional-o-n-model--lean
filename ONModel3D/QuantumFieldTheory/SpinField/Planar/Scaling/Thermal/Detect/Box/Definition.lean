module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Prediction

/-! Comparison of several separated walls with independent free cubes, in a
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {β : ℝ}

/-- Joint wall comparison for a fixed number of mutually separated cubes.
The constant is uniform in all bounded Borel functions of those walls. -/
def WallBound (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) {n : ℕ}
    (x : Fin n → Site) (r : ℕ) (C : ℝ) : Prop :=
  ∀ F : Fin n → Observable, (∀ i, IsBoundedObservable (F i)) →
    (∀ i, DependsOn (F i) (cubeWall r : Set Site)) →
      (∫ σ, |boxWord x F σ| ∂ν.toMeasure) ≤
        C * ∏ i, ∫ σ, |F i σ| ∂(freeCube β r).toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
