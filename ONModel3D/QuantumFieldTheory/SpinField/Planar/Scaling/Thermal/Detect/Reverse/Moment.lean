module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-! The reverse comparison between the free cube and the full state of a
row. The constants are common to all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction
open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {β : ℝ}

/-- The subexponential change of law for one box. The bounded test may
already include the expectation over a common set of private marks. -/
def ReverseAt (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (γ c C : ℝ) : Prop :=
  ∀ f : Observable, Measurable f → DependsOn f (box r : Set Site) →
    (∀ σ, f σ ∈ Set.Icc 0 1) → ∀ H : ℝ, 0 ≤ H →
    (∫ σ, f σ ∂ν.toMeasure) ≤ Real.exp (-H) →
      (∫ σ, f σ ∂(freeCube β r).toMeasure) ≤ C * Real.exp (-(c * H ^ γ))

def ReverseMoment (γ c C : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ReverseAt β ν r γ c C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
