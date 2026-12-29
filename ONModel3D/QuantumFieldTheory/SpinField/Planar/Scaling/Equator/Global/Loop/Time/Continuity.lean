module

public import UniqueCFT.Selection.Loop.Shift
public import UniqueCFT.Selection.PotentialTime
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-! # Continuity of the exponential time average

Translate the kernel while keeping the measured function fixed. Within
unit distance of the center the old kernel, multiplied by exp α, dominates
every translated kernel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real
open UniqueCFT.Selection
open UniqueCFT.Selection.Loop (Weighted smooth kernel_shift)
open scoped Topology

theorem continuous_smooth {α : ℝ} {G : ℝ → ℝ} (hα : 0 < α) (hm : Measurable G)
    (hg : Weighted α G 0) : Continuous (smooth α G) := by
  let f (t u : ℝ) := timeKernel α (u-t) * G u
  have he : smooth α G = fun t => ∫ u, f t u := by
    ext t
    rw [← integral_add_left_eq_self (f t) t]
    simp only [smooth, f, add_sub_cancel_left]
  rw [he, continuous_iff_continuousAt]
  intro t
  have hi : Integrable (f t) := by
    have hw := hg.all hα hm t
    unfold Weighted at hw
    simpa only [f, sub_eq_neg_add, add_neg_cancel_left] using hw.comp_add_left (-t)
  refine continuousAt_of_dominated (F := f) ?_ ?_ (hi.norm.const_mul (exp α)) ?_
  · exact .of_forall fun s => (((continuous_timeKernel α).measurable.comp
      (measurable_id'.sub_const s)).mul hm).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t zero_lt_one] with s hs
    filter_upwards with u
    have h := kernel_shift hα (s := s-t) (A := 1)
      (by rw [← Real.dist_eq]; exact (Metric.mem_ball.mp hs).le) (u-t)
    rw [sub_sub_sub_cancel_right, mul_one] at h
    simp only [f, norm_mul, Real.norm_eq_abs, abs_of_nonneg (timeKernel_nonneg hα _)]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  exact .of_forall fun u => ((continuous_timeKernel α).comp
    (continuous_const.sub continuous_id')).continuousAt.mul continuousAt_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
