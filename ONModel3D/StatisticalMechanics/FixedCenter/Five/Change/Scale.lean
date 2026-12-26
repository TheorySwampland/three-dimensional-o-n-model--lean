module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Budget
import Mathlib.Tactic.Positivity

/-! Uniform scale constants for the scalar displacement estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change

open MeasureTheory
open Coordinate (scale)

theorem Moment.log_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [NeZero μ]
    {U : X → ℝ} {M : ℝ} (h : Moment μ U M) :
    Real.log (∫ x, Real.exp (U x) ∂μ) ≤ M :=
  (Real.log_le_iff_le_exp (integral_exp_pos h.integrable)).mpr h.integral_le

/-- The square of the derivative scale after cancellation of the width. -/
def scaleSq : ℝ := (2 * Coordinate.bound) ^ 2

theorem scaleSq_nonneg : 0 ≤ scaleSq := sq_nonneg _

theorem scale_sq_mul {b : ℝ} (hb : 0 < b) : scale b ^ 2 * b ^ 2 = scaleSq := by
  rw [← mul_pow, scale, div_mul_cancel₀ _ hb.ne', scaleSq]

/-- A constant independent of the number of sites, replica count, noise,
and cutoff parameters. -/
def factor (D C A : ℝ) : ℝ :=
  1 + 3 * (4 * D + 2) +
    (((4 * D ^ 2 + 10) * scaleSq * C + 2 * C) +
      48 * scaleSq * Real.exp (1 / 2) + 2 * C +
      2 * scaleSq * (2 * D + 2 + A + Real.exp (Angular.price D 3)) + (A + D ^ 2 / 2))

theorem factor_pos {D C A : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    0 < factor D C A := by
  unfold factor scaleSq
  positivity

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Change
end
