module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Past

/-! Angular disintegration of the compensated logarithmic increment.
No principal value is needed after subtracting the tangent term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set

def bias (F : ℝ → ℝ) (s c : ℝ) := ∫ x, jump F s (shift c x)

variable {F : ℝ → ℝ}

theorem jump_integrable (h : Density F) (s : ℝ) : Integrable (jump F s) law := by
  obtain ⟨B, hB, hb⟩ := h.smooth
  exact (square_integrable.const_mul B).mono'
    (continuous_jump h.diff.continuous s).aestronglyMeasurable
      (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (jump_bound h.diff hB hb s v))

theorem fixed_integrable (h : Density F) (s c : ℝ) :
    Integrable (fun x => jump F s (shift c x)) := by
  obtain ⟨B, hB, hb⟩ := h.smooth
  have hs : Measurable (shift c) := measurable_shift.comp (measurable_const.prodMk measurable_id)
  exact ((shift_integrable c).const_mul B).mono'
    ((continuous_jump h.diff.continuous s).measurable.comp hs).aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.norm_eq_abs _).trans_le (jump_bound h.diff hB hb s _))

theorem bias_integrable (h : Density F) (s : ℝ) : Integrable (bias F s) angle :=
  ((integrable_law (continuous_jump h.diff.continuous s).measurable).mp
    (jump_integrable h s)).integral_prod_left

theorem bias_integral (h : Density F) (s : ℝ) : (∫ c, bias F s c ∂angle) = drift law F s := by
  rw [integral_angle, drift,
    integral_law (continuous_jump h.diff.continuous s).measurable (jump_integrable h s)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
end
