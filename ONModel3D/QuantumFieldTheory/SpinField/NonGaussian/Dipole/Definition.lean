module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Label

/-! The two local scales and labelled circle characters of
`large-charge/dipole.md`. A repeated entry in a list is a separate leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- Average of the ordinary two-point function in a centered cube. -/
def magnetic (r : ℕ) : ℝ := boxSum ν r / (box r).card

/-- Average of the charge-two two-point function. Its square root is
the cost of one separated double insertion. -/
def harmonic (r : ℕ) : ℝ := Charge.mass ν r / (box r).card

/-- The real part of a Fourier coefficient of the original spin law. -/
def corr (p : XY.Charge Site) : ℝ :=
  ∫ σ, XY.re (p (fun x => XY.point (σ x))) ∂ν.toMeasure

/-- Two opposite double insertions with an additional oriented dipole. -/
def mixed (x y i j : Site) : ℝ :=
  ∫ σ, XY.re (XY.point (σ x) ^ 2 / XY.point (σ y) ^ 2 *
    (XY.point (σ i) / XY.point (σ j))) ∂ν.toMeasure

/-- Two positive and two negative double insertions. -/
def doublePair (x y u v : Site) : ℝ :=
  ∫ σ, XY.re ((XY.point (σ x) * XY.point (σ y) /
    (XY.point (σ u) * XY.point (σ v))) ^ 2) ∂ν.toMeasure

/-- Pair a fixed negative leg with the normalized magnetic window. -/
def fixedAverage (R : ℕ) (x y : Site) : ℝ :=
  Charge.weight ν R * ∑ u ∈ box R, Bridge.fourPoint ν x x y u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
end
