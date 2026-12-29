module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Frame

/-! # Error on every union of cells of the inner record -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open scoped InnerProductSpace

variable {H E J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J] [CompleteSpace H]
    {u : J → H} (v : J → E)

theorem align_apply (hu : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0) (i : J) :
    align u v (u i) = (‖u i‖ : ℂ) • direction (v i) := by
  classical
  rw [align,ContinuousLinearMap.comp_apply,frame_apply,Finset.sum_eq_single i]
  · rw [frame_coeff,direction_self]
  · intro j _ hji
    rw [frame_coeff,direction,inner_smul_left,hu _ _ hji,mul_zero,zero_smul]
  · simp

theorem align_error (hu : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0) (i : J) :
    ‖align u v (u i) - v i‖ ≤ |‖u i‖ - ‖v i‖| := by
  rw [align_apply v hu]
  have he : (‖u i‖ : ℂ) • direction (v i) - v i =
      ((‖u i‖ - ‖v i‖ : ℝ) : ℂ) • direction (v i) := by
    rw [Complex.ofReal_sub,sub_smul,direction_scale]
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (direction_bound _)

theorem align_event (hu : ∀ i j, i ≠ j → ⟪u i,u j⟫_ℂ = 0)
    (P : J → Prop) [DecidablePred P] :
    ‖align u v (∑ i, if P i then u i else 0) - (∑ i, if P i then v i else 0)‖ ≤
      ∑ i, |‖u i‖ - ‖v i‖| := by
  rw [map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : P i
  · simpa only [hi,ite_true] using align_error v hu i
  · simp [hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
