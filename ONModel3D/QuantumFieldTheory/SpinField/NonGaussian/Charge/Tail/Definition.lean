module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition

/-! Real and complex second-harmonic averages in a subbox. Their scale
uses the ambient box and the cardinality uses the actual subbox. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram

def q (σ : SpinConfiguration 2) (x : Site) : ℝ :=
  XY.re (XY.point (σ x) ^ 2)

def scale (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  Real.sqrt (mass ν R / (box R).card)

def average (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (D : Finset Site)
    (σ : SpinConfiguration 2) : ℝ :=
  (∑ x ∈ D, q σ x) / (scale ν R * D.card)

def complexAverage (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (D : Finset Site)
    (σ : SpinConfiguration 2) : ℂ :=
  (∑ x ∈ D, (XY.point (σ x) : ℂ)^2) / ((scale ν R * D.card : ℝ) : ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
