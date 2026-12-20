module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Fejer
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! The inverse-square frequency weight is locally integrable in three
dimensions. Its integral over a ball scales linearly with the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open scoped Pointwise

def inverseSquare (p : Point 2) : ℝ := (‖p‖^2)⁻¹

theorem inverseSquare_nonneg (p : Point 2) : 0 ≤ inverseSquare p := by
  unfold inverseSquare
  positivity

theorem integrableOn_inverseSquare (r : ℝ) :
    IntegrableOn inverseSquare (Metric.closedBall 0 r) := by
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  have h : LocallyIntegrable inverseSquare volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2) (by omega)
      (by rw [hd]; norm_num)
    · filter_upwards with p
      rw [Real.norm_of_nonneg (inverseSquare_nonneg p),one_mul,
        Real.rpow_neg (norm_nonneg _), Real.rpow_two]
      exact le_rfl
    · unfold inverseSquare
      exact (by fun_prop : Measurable (fun p : Point 2 => (‖p‖^2)⁻¹)).aestronglyMeasurable
  exact h.integrableOn_isCompact (isCompact_closedBall _ _)

def inverseSquareMass : ℝ := ∫ p in Metric.closedBall 0 1, inverseSquare p

theorem inverseSquareMass_nonneg : 0 ≤ inverseSquareMass :=
  integral_nonneg inverseSquare_nonneg

theorem integral_inverseSquare {r : ℝ} (hr : 0 < r) :
    (∫ p in Metric.closedBall 0 r, inverseSquare p) = r * inverseSquareMass := by
  have h := Measure.setIntegral_comp_smul_of_pos volume inverseSquare (Metric.closedBall 0 1) hr
  have he (p : Point 2) : inverseSquare (r • p) = (r^2)⁻¹ * inverseSquare p := by
    rw [inverseSquare,inverseSquare,norm_smul,Real.norm_of_nonneg hr.le,mul_pow,mul_inv]
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  rw [smul_closedBall' hr.ne',smul_zero,Real.norm_of_nonneg hr.le,mul_one,hd,smul_eq_mul] at h
  simp only [he,integral_const_mul] at h
  apply mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 3 hr.ne'))
  rw [← h,inverseSquareMass]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
