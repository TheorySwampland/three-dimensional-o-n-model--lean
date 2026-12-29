module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Factor
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Surface

/-! The estimate of the six main faces, with constants for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Reverse
open Critical NonGaussian Filter MeasureTheory Real
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stiffness.Frozen (crossing)
open Detect.Door

variable {β : ℝ}

/-- Average in the full state after deleting precisely the main face groups. -/
def partialMean (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (k m : ℕ) (f : Observable) :=
  ∫ σ, f σ * factor β ν (faces k m) σ ∂ν.toMeasure

/-- The event-sensitive estimate obtained by interpolating the six faces. -/
def FaceBound (c C : ℝ) (J : ℕ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ f, Test r f → ∀ H : ℝ, 0 ≤ H →
    (∫ σ, f σ ∂ν.toMeasure) ≤ exp (-H) →
    ∀ k : ℕ, r ≤ 2 * k → k ≤ r → ∀ m : ℕ, J ≤ m → J * m ≤ r →
      partialMean β ν k m f ≤ faceCost c C r m H

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Reverse
end
