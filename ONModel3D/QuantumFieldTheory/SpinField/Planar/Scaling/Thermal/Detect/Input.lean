module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization

/-! Every row satisfies the positivity, translation and Gibbs inputs of
the scaling analysis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open MeasureTheory StatisticalMechanics

theorem Row.input {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : Row β ν) :
    NonGaussian.Mesh.Input ν := by
  rw [hν.state]
  exact Length.input ⟨β,hν.band⟩

theorem Row.boxSum_pos {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : Row β ν)
    (n : ℕ) : 0 < NonGaussian.boxSum ν n :=
  zero_lt_one.trans_le
    (Critical.one_le_susceptibility hν.input.positive.twoPoint_nonneg n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
