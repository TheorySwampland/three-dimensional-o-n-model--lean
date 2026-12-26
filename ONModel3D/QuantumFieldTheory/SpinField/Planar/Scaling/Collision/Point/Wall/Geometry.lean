module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Position

/-! Exact reflection geometry at a continuum coordinate plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Wall

open QFTInfra.Foundation

variable (w : Wall)

theorem mirror_gap (x : Point 2) : w.gap (w.mirror x) = -w.gap x := by
  simp only [gap,mirror,ite_true]
  split <;> ring

theorem mirror_mirror (x : Point 2) : w.mirror (w.mirror x) = x := by
  funext j
  by_cases h : j = w.axis <;> simp [mirror,h]

theorem mirror_injective : Function.Injective w.mirror :=
  (show Function.Involutive w.mirror from w.mirror_mirror).injective

theorem gap_continuous : Continuous w.gap := by
  unfold gap
  cases w.above
  · exact continuous_const.sub (continuous_apply w.axis)
  · exact (continuous_apply w.axis).sub continuous_const

theorem mirror_isometry : Isometry w.mirror := by
  refine Isometry.of_dist_eq fun x y => ?_
  have he (j : Fin 3) : ‖(w.mirror x - w.mirror y) j‖₊ = ‖(x - y) j‖₊ := by
    simp only [Pi.sub_apply,mirror]
    by_cases hj : j = w.axis
    · rw [ite_eq_left hj,ite_eq_left hj,sub_sub_sub_cancel_left]
      apply Subtype.ext
      exact norm_sub_rev _ _
    · rw [ite_eq_right hj,ite_eq_right hj]
  simp only [dist_eq_norm,Pi.norm_def,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Wall
