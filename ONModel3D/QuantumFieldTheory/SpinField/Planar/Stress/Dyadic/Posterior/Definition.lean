module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Gaussian reports on a finite table and the two mixed score cumulants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- Noise variance one in each scalar channel. -/
def likelihood (S : I → Ω → ℝ) (y : I → ℝ) (ω : Ω) : ℝ :=
  Real.exp (-(∑ i, (y i - S i ω) ^ 2) / 2)

/-- Expectation at report `y`, using the stated prior even if the report
is sampled under a different spin law. -/
def posterior (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ) (y : I → ℝ) (X : Ω → ℝ) : ℝ :=
  (∫ ω, X ω * likelihood S y ω ∂ν.toMeasure) / (∫ ω, likelihood S y ω ∂ν.toMeasure)

abbrev Axis := Fin 2 × Fin 3

variable (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Axis → Fin 2 → Ω → ℝ) (y : I × Fin 2 → ℝ)

/-- Derivative of the log likelihood at a single position with two
magnetic components. The velocity already includes the mesh factor. -/
def score (i : I) (b : Axis) (ω : Ω) : ℝ :=
  ∑ j : Fin 2, (y (i, j) - S (i, j) ω) * V i b j ω

/-- Second and third joint cumulants. -/
def mixed (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) : ℝ :=
  let P := posterior ν S y
  match n, i, b with
  | 2, i, b =>
    let X := score S V y (i 0) (b 0)
    let Y := score S V y (i 1) (b 1)
    P (X * Y) - P X * P Y
  | 3, i, b =>
    let X := score S V y (i 0) (b 0)
    let Y := score S V y (i 1) (b 1)
    let Z := score S V y (i 2) (b 2)
    P (X * Y * Z) - P (X * Y) * P Z - P (X * Z) * P Y - P (Y * Z) * P X +
      2 * P X * P Y * P Z
  | _, _, _ => 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
