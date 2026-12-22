module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Definition

/-! The square of the real magnetic reading and its mixed moment with
the second harmonic, as in the two identities (10) of the charge criterion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

def square (R : ℕ) (σ : SpinConfiguration 2) : ℝ :=
  (window ν R σ).re ^ 2

def mixed (R : ℕ) (x y : Site) : ℝ :=
  ∫ σ, ‖window ν R σ‖^2 * XY.re ((XY.point (σ x) / XY.point (σ y))^2) ∂ν.toMeasure

def cov (f g : SpinConfiguration 2 → ℝ) : ℝ :=
  (∫ σ, f σ * g σ ∂ν.toMeasure) -
    (∫ σ, f σ ∂ν.toMeasure) * ∫ σ, g σ ∂ν.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
