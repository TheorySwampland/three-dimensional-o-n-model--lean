module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Axis

/-! Separate the finite stopping estimate, the gain in the second
harmonic, and their consequence for every prefix of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory NonGaussian

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

def PowerBound : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
    Qualification.amplitude ν R ≤ C * (R : ℝ) ^ (-δ) * (boxSum ν R / (R : ℝ) ^ 3)

def PrefixGrowth : Prop :=
  ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ R : ℕ, 2 ≤ R →
    c * (R : ℝ) ^ ε ≤ prefixMaximum ν R

/-- Finite stopping combined with the reflection lower bound.
The two radii are independent throughout the admissible range. -/
def FoldBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, 16 ≤ R → ∀ l : ℕ, 1 ≤ l → 8*l ≤ R →
    1 ≤ C * (prefixMaximum ν R ^ 4 * Real.sqrt ((l : ℝ) / R) +
      prefixMaximum ν R ^ 3 * (R : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt ((R : ℝ) / l) *
        Qualification.amplitude ν l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
end
