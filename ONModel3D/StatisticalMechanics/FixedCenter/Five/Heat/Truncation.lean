module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Curvature
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! The even cost in `centerstep/heat.md`. Curvature is one in the central interval,
then decays as the inverse square of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set Transport

variable {h x : ℝ}

/-- A smooth, strictly convex cost with exact quadratic core of radius `h`. -/
def truncated (h x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, truncatedSlope h t

theorem hasDerivAt_truncated (hh : 0 < h) (x : ℝ) :
    HasDerivAt (truncated h) (truncatedSlope h x) x := by
  have hc := continuous_truncatedSlope hh
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_truncated (hh : 0 < h) : deriv (truncated h) = truncatedSlope h :=
  funext fun x => (hasDerivAt_truncated hh x).deriv

theorem deriv_deriv_truncated (hh : 0 < h) :
    deriv (deriv (truncated h)) = truncatedCurvature h := by
  rw [deriv_truncated hh]
  exact funext fun x => (hasDerivAt_truncatedSlope hh x).deriv

theorem regular_truncated (hh : 0 < h) : RegularCost (truncated h) (2 * h) := by
  have hcd : ContDiff ℝ 2 (truncated h) := by
    refine (contDiff_succ_iff_deriv (n := 1)).mpr
      ⟨fun x => (hasDerivAt_truncated hh x).differentiableAt, by simp, ?_⟩
    rw [contDiff_one_iff_deriv, deriv_deriv_truncated hh, deriv_truncated hh]
    exact ⟨fun x => (hasDerivAt_truncatedSlope hh x).differentiableAt,
      continuous_truncatedCurvature hh⟩
  refine ⟨⟨hcd, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [deriv_deriv_truncated hh]
    exact truncatedCurvature_pos hh
  · simp [truncated]
  · simp [deriv_truncated hh, truncatedSlope]
  · rw [deriv_deriv_truncated hh]
    exact truncatedCurvature_le hh
  · rw [deriv_truncated hh]
    exact abs_truncatedSlope_le hh

theorem deriv_truncated_eq (hh : 0 < h) (hx : |x| ≤ h) : deriv (truncated h) x = x := by
  rw [deriv_truncated hh, truncatedSlope_eq hh hx]

theorem deriv_deriv_truncated_eq (hh : 0 < h) (hx : |x| ≤ h) :
    deriv (deriv (truncated h)) x = 1 := by
  rw [deriv_deriv_truncated hh, truncatedCurvature_eq hh hx]

theorem truncated_even (h : ℝ) : Function.Even (truncated h) := by
  intro t
  have he := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (truncatedSlope h)
  simp only [truncatedSlope_neg, intervalIntegral.integral_neg, neg_zero] at he
  rw [truncated, truncated, intervalIntegral.integral_symm (-t) 0, ← he, neg_neg]

theorem truncated_abs (h x : ℝ) : truncated h |x| = truncated h x := by
  rcases abs_choice x with e|e
  · rw [e]
  · rw [e, truncated_even h x]

theorem truncated_eq (hh : 0 < h) (hx : |x| ≤ h) : truncated h x = x ^ 2 / 2 := by
  have he : EqOn (truncatedSlope h) (fun t => t) (uIcc 0 x) :=
    fun _ hy => truncatedSlope_eq hh (abs_le_of_mem_segment hx hy)
  rw [truncated, intervalIntegral.integral_congr he, integral_id]
  simp

theorem truncated_le_sq (hh : 0 < h) (x : ℝ) : truncated h x ≤ x ^ 2 / 2 := by
  have he := intervalIntegral.integral_mono_on (abs_nonneg x)
    ((continuous_truncatedSlope hh).intervalIntegrable (μ := volume) _ _)
    (continuous_id'.intervalIntegrable _ _) (fun _ hy => truncatedSlope_le hh hy.1)
  rw [← truncated_abs h x, truncated]
  exact he.trans_eq (by rw [integral_id, sq_abs]; simp)

theorem truncated_ge (hh : 0 < h) (hx : h ≤ |x|) : h * |x| / 2 ≤ truncated h x := by
  have hb := (regular_truncated hh).bregman |x| h
  have h0 := (abs_of_pos hh).le
  rw [truncated_eq hh h0, deriv_truncated_eq hh h0] at hb
  rw [← truncated_abs h x]
  nlinarith only [hb, sq_nonneg (deriv (truncated h) |x| - h),
    mul_nonneg hh.le (sub_nonneg.mpr hx)]

theorem truncated_le_square (hh : 0 < h) (x : ℝ) :
    truncated h x ≤ x ^ 2 :=
  (truncated_le_sq hh x).trans (by linarith [sq_nonneg x])

theorem truncated_flat (hh : 0 < h) (x : ℝ) (hx : x ∈ Icc 0 h) :
    deriv (deriv (truncated h)) x = 1 :=
  deriv_deriv_truncated_eq hh (by rw [abs_of_nonneg hx.1]; exact hx.2)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
