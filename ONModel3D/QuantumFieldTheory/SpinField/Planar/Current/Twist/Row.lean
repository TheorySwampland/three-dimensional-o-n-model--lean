module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Pressure

/-! Exponential screening and the angular bound from the single-root
experiment, a chemical-potential comparison and a field test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open MeasureTheory NonGaussian Threshold
open Current.Field (magnet dose)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Row.SingleRoot.bounded (hr : Row.SingleRoot ν) (hν : IsFreeBoundaryState betaChi ν)
    {B : ℝ} (hB : 0 < B) {J k : ℕ} (hJ : 1 ≤ J)
    (ht : ∀ s : ℕ, k ≤ s → ∃ t : ℕ, 1 ≤ t ∧ t ≤ s ∧ s ≤ J * t ∧
      magnet (dose ν t) ≤ B * Real.sqrt (boxDensity ν t)) : BoundedTwist :=
  bounded_of_sparse_test hν (hr.estimate hν) pressure_comparison hB hJ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
