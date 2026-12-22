module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle

/-! The second harmonic of the XY spin and the constant magnetic window
of the charge criterion. The window has its own finite-volume normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

/-- Charge-two correlation, with the origin as the reference point. -/
def kernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) : ℝ :=
  ∫ σ, XY.re ((XY.point (σ x) / XY.point (σ 0)) ^ 2) ∂ν.toMeasure

def mass (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  ∑ x ∈ box R, kernel ν x

/-- The record condition is imposed only up to the current radius. -/
def Regular (Y : ℕ → ℝ) (ε C : ℝ) (R : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ R → Y r ≤ C * ((r : ℝ) / R) ^ ε * Y R

/-- The zero-field magnetic reading before normalization. -/
def total (R : ℕ) (σ : SpinConfiguration 2) : ℂ :=
  ∑ x ∈ box R, (XY.point (σ x) : ℂ)

def variance (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  ∫ σ, ‖total R σ‖ ^ 2 ∂ν.toMeasure

def weight (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  (Real.sqrt (variance ν R))⁻¹

def window (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (σ : SpinConfiguration 2) : ℂ :=
  (weight ν R : ℂ) * total R σ

def gap (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  1 - (∫ σ, ‖window ν R σ‖ ^ 4 ∂ν.toMeasure) / 2

def fusion (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x : Site) : ℝ :=
  ∫ σ, ((window ν R σ) ^ 2 * conj (XY.point (σ x) : ℂ) ^ 2).re ∂ν.toMeasure

def overlap (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) : ℝ :=
  ∑ x ∈ box R, fusion ν R x ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
