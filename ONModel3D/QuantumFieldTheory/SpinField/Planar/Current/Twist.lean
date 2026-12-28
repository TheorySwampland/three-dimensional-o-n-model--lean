module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Pressure

/-! The actual standard cylinder at the XY susceptibility threshold.
`Twist.pressure_comparison` bounds the bulk gain by the real transverse
kernel. `Twist.standard_price` controls the curvature at any radius
from one chemical pressure test. The two estimates apply to the same
selected positive-field state used for the magnetization test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open MeasureTheory NonGaussian Threshold
open Current.Field (dose magnet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- A positive-field test at the variance dose gives the full cylinder
bound as soon as the inner box has the weighted row estimate. -/
theorem bounded_of_magnetization (hν : IsFreeBoundaryState betaChi ν)
    (hr : RowEstimate ν)
    (hm : ∃ B : ℝ, 1 ≤ B ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s)) : BoundedTwist := by
  obtain ⟨B,hB,ht⟩ := hm
  exact bounded_of_test hν hr pressure_comparison (zero_lt_one.trans_le hB) ht

/-- Uniform hitting at a single root and strict growth of the charge
susceptibility suffice. The magnetic test uses precisely these same
two hypotheses at the critical temperature. -/
theorem bounded_of_regular (hν : IsFreeBoundaryState betaChi ν)
    {δ A : ℝ} (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j))
    (hs : Row.SingleRoot ν) : BoundedTwist :=
  bounded_of_magnetization hν (hs.estimate hν) (Field.dose_upper hν hδ hA hy hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
