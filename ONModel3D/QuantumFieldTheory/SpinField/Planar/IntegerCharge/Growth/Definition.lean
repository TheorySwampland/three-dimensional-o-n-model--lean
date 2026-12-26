module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Definition.Euclidean

/-!
# The charge-two correlation and the magnetic box sum

The susceptibility uses the full spin dot product. Its largest normalized
value up to R and the bubble at R have different scale quantifiers.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory NonGaussian

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- Square root of the second harmonic correlation on a coordinate axis. -/
def secondAmplitude (R : ℕ) : ℝ :=
  Real.sqrt (axis ν ⟨2, two_ne_zero⟩ R)

/-- Maximum of Xᵣ/r^(3/2) over all positive integer radii up to R. -/
def prefixMaximum (R : ℕ) : ℝ :=
  sSup ((fun r : ℕ => boxSum ν r / (r : ℝ) ^ (3 / 2 : ℝ)) '' Set.Icc 1 R)

/-- Sum of the squared ordinary two-point function over the entire centered cube. -/
def bubble (R : ℕ) : ℝ :=
  ∑ x ∈ box R, (twoPoint ν x) ^ 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
end
