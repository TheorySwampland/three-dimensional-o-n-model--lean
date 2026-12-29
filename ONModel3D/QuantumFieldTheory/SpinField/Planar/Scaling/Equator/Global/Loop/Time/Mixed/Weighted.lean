module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Side.Transfer

/-! # Signed readings with an affine unit-window estimate

Apply the nonnegative window bound to the absolute value before
taking the signed reading. A common envelope on the rows then
passes to their probability average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop

variable {α C : ℝ} {Y : ℝ → ℝ}

/-- The closed and interval conventions for the same unit-window test. -/
theorem unit_window_iff (t : ℝ) :
    (IntervalIntegrable Y volume t (t+1) ∧ (∫ v in t..t+1, |Y v|) ≤ C*(1+|t|)) ↔
      (IntegrableOn Y (Icc t (t+1)) ∧ (∫ v in Icc t (t+1), |Y v|) ≤ C*(1+|t|)) := by
  have ht : t ≤ t+1 := le_add_of_nonneg_right zero_le_one
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht,
    intervalIntegral.integral_of_le ht,integral_Icc_eq_integral_Ioc]

theorem weighted_of_unit_signed (hα : 0 < α) (hm : Measurable Y)
    (hi : ∀ t, IntervalIntegrable Y volume t (t+1))
    (hw : ∀ t, (∫ v in t..t+1, |Y v|) ≤ C*(1+|t|)) : Weighted α Y 0 := by
  have ht (t : ℝ) := (unit_window_iff t).mp ⟨hi t,hw t⟩
  have hh := Solo.Side.weighted_of_unit (Y := fun v => |Y v|) hα
    (by fun_prop) (fun _ => abs_nonneg _) (fun t => (ht t).1.abs) (fun t => (ht t).2)
  have hf : Measurable (fun v => timeKernel α v * Y (0+v)) :=
    (measurable_kernel α).mul (hm.comp (measurable_const.add measurable_id))
  apply (integrable_norm_iff hf.aestronglyMeasurable).mp
  simpa only [Weighted,Real.norm_eq_abs,abs_mul,abs_of_nonneg (timeKernel_nonneg hα _)] using hh

theorem mixed_weighted {J : ℝ → ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hα : 0 < α) (hm : Measurable (Function.uncurry J))
    (h : ∀ᵐ z ∂μ, ∀ t : ℝ, IntervalIntegrable (J z) volume t (t+1) ∧
      (∫ v in t..t+1, |J z v|) ≤ C*(1+|t|)) :
    Weighted α (fun v => ∫ z, J z v ∂μ) 0 :=
  weighted_of_unit_signed hα hm.stronglyMeasurable.integral_prod_left.measurable
    (fun t => (mixed hm h t (t+1)).1) (mixed_bound hm h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
