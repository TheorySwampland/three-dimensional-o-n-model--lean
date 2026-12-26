module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Prefix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

/-! Lattice power bounds at the free susceptibility threshold of the three-dimensional XY model. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth

open MeasureTheory NonGaussian

/-- At every positive radius the second harmonic loses a power relative
to the ordinary magnetic box average. -/
theorem charge_two_power_bound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ R : ℕ, 1 ≤ R →
      secondAmplitude ν R ≤ C * (R : ℝ) ^ (-δ) * (boxSum ν R / (R : ℝ) ^ 3) := by
  rw [secondAmplitude_eq]
  exact power hν

/-- Every prefix of radii has a large normalized susceptibility. The
bubble bound holds at the specified radius itself, with twice the exponent. -/
theorem box_and_bubble_growth (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε c₁ c₂ : ℝ, 0 < ε ∧ 0 < c₁ ∧ 0 < c₂ ∧ ∀ R : ℕ, 2 ≤ R →
      c₁ * (R : ℝ) ^ ε ≤ prefixMaximum ν R ∧
      c₂ * (R : ℝ) ^ (2 * ε) ≤ bubble ν R :=
  bubbleGrowth (prefixGrowth_of_power hν (power hν))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth
