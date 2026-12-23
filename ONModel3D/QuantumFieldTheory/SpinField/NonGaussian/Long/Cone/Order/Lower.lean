module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Field

/-! Integrability and lower bounds for the potential of a window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Metric
open Height.Wave (Space)
open State (Window)
open scoped ENNReal

variable {G f κ : Space → ℝ} {ρ : ℝ}

theorem Regular.shift (hG : Regular G) (hf : Continuous f) (hc : HasCompactSupport f) (x : Space) :
    Integrable fun y => G (x-y) * f y := by
  have h := (hc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hG.locally hf) x
  have h' := h.integrable.comp_sub_left x
  refine h'.congr (.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.mul_apply',sub_sub_cancel]

/-- The potential of a window is bounded below on every ball. -/
theorem Regular.pot_lower (hG : Regular G) (hκ : Window κ ρ) (hp : 0 < ∫ y, κ y) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ‖x‖ ≤ R → c ≤ pot G κ x := by
  obtain ⟨c,hc,hl⟩ := hG.lower (R+ρ)
  refine ⟨c * ∫ y, κ y,mul_pos hc hp,fun x hx => ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae ((Window.integrable hκ).const_mul c)
    (hG.shift hκ.continuous (Window.compact hκ) x) ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) x)] with y hy
  by_cases hr : ρ < ‖y‖
  · simp only [hκ.outside y hr,mul_zero,le_refl]
  · refine mul_le_mul_of_nonneg_right (hl _ (sub_ne_zero.mpr fun h => hy h.symm) ?_) (hκ.nonneg y)
    exact (norm_sub_le _ _).trans (add_le_add hx (not_lt.mp hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
