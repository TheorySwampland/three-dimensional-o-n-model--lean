module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall

/-! The reverse comparison between a free cube and the free state.
A variable logarithmic threshold also treats tests of zero expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The subexponential change of law for one box. The bounded test may
already include the expectation over a common set of private marks. -/
def ReverseAt (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (γ c C : ℝ) : Prop :=
  ∀ f : Observable, Measurable f → DependsOn f (box r : Set Site) →
    (∀ σ, f σ ∈ Set.Icc 0 1) → ∀ H : ℝ, 0 ≤ H →
    (∫ σ, f σ ∂ν.toMeasure) ≤ Real.exp (-H) →
      (∫ σ, f σ ∂(freeCube r).toMeasure) ≤ C * Real.exp (-(c * H ^ γ))

def ReverseMoment (ν : ProbabilityMeasure (SpinConfiguration 2)) (γ c C : ℝ) : Prop :=
  ∀ᶠ r : ℕ in atTop, ReverseAt ν r γ c C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
