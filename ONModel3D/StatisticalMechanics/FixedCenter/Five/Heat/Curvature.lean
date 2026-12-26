module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Bregman
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A continuous, strictly positive curvature equal to one near zero. Its integral
is bounded by twice the truncation length on the entire real line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory Set

variable {h x : ℝ}

/-- Second derivative of the truncated cost, with integrable inverse-square tails. -/
def truncatedCurvature (h x : ℝ) : ℝ := (h / max h |x|) ^ 2

/-- Slope with the prescribed curvature, normalized to vanish at the origin. -/
def truncatedSlope (h x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, truncatedCurvature h t

theorem continuous_truncatedCurvature (hh : 0 < h) : Continuous (truncatedCurvature h) :=
  (continuous_const.div (continuous_const.max continuous_abs)
    fun _ => (lt_of_lt_of_le hh (le_max_left _ _)).ne').pow _

theorem truncatedCurvature_pos (hh : 0 < h) (x : ℝ) : 0 < truncatedCurvature h x :=
  pow_pos (div_pos hh (hh.trans_le (le_max_left _ _))) _

theorem truncatedCurvature_le (hh : 0 < h) (x : ℝ) : truncatedCurvature h x ≤ 1 :=
  pow_le_one₀ (div_nonneg hh.le (hh.le.trans (le_max_left _ _)))
    ((div_le_one (hh.trans_le (le_max_left _ _))).mpr (le_max_left _ _))

theorem truncatedCurvature_eq (hh : 0 < h) (hx : |x| ≤ h) : truncatedCurvature h x = 1 := by
  rw [truncatedCurvature, max_eq_left hx, div_self hh.ne', one_pow]

theorem truncatedSlope_neg (h x : ℝ) : truncatedSlope h (-x) = -truncatedSlope h x := by
  have he := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) (truncatedCurvature h)
  have hneg (t : ℝ) : truncatedCurvature h (-t) = truncatedCurvature h t := by
    rw [truncatedCurvature, abs_neg, truncatedCurvature]
  simp only [hneg, neg_zero] at he
  rw [truncatedSlope, truncatedSlope, intervalIntegral.integral_symm (-x) 0, ← he]

theorem abs_le_of_mem_segment (hx : |x| ≤ h) {y : ℝ} (hy : y ∈ uIcc 0 x) : |y| ≤ h := by
  have h0 := (abs_nonneg x).trans hx
  rcases mem_uIcc.mp hy with hy|hy
  · exact (abs_le_max_abs_abs hy.1 hy.2).trans (max_le (by rw [abs_zero]; exact h0) hx)
  · exact (abs_le_max_abs_abs hy.1 hy.2).trans (max_le hx (by rw [abs_zero]; exact h0))

theorem truncatedSlope_eq (hh : 0 < h) (hx : |x| ≤ h) : truncatedSlope h x = x := by
  have he : EqOn (truncatedCurvature h) (fun _ => 1) (uIcc 0 x) :=
    fun _ hy => truncatedCurvature_eq hh (abs_le_of_mem_segment hx hy)
  rw [truncatedSlope, intervalIntegral.integral_congr he, intervalIntegral.integral_const,
    smul_eq_mul, mul_one, sub_zero]

theorem truncatedSlope_nonneg (hh : 0 < h) (hx : 0 ≤ x) : 0 ≤ truncatedSlope h x :=
  intervalIntegral.integral_nonneg hx fun t _ => (truncatedCurvature_pos hh t).le

theorem truncatedSlope_le (hh : 0 < h) (hx : 0 ≤ x) : truncatedSlope h x ≤ x := by
  have he := intervalIntegral.integral_mono_on hx
    ((continuous_truncatedCurvature hh).intervalIntegrable (μ := volume) _ _)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun t _ => truncatedCurvature_le hh t)
  simpa only [truncatedSlope, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] using he

theorem truncatedSlope_tail (hh : 0 < h) (hx : h ≤ x) :
    truncatedSlope h x = 2 * h - h ^ 2 * x⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ uIcc h x) :
      HasDerivAt (fun u => -(h ^ 2) * u⁻¹) (truncatedCurvature h t) t := by
    rw [uIcc_of_le hx] at ht
    have ht' := hh.trans_le ht.1
    refine ((hasDerivAt_inv ht'.ne').const_mul (-(h ^ 2))).congr_deriv ?_
    rw [truncatedCurvature, abs_of_pos ht', max_eq_right ht.1, div_pow]
    ring
  have hi := (continuous_truncatedCurvature hh).intervalIntegrable (μ := volume)
  have ha := intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h x)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi h x)] at ha
  have he := truncatedSlope_eq hh (le_of_eq (abs_of_pos hh))
  unfold truncatedSlope at he ⊢
  rw [← ha, he]
  field_simp
  ring

theorem abs_truncatedSlope_le (hh : 0 < h) (x : ℝ) : |truncatedSlope h x| ≤ 2 * h := by
  have hu (t : ℝ) (ht : 0 ≤ t) : |truncatedSlope h t| ≤ 2 * h := by
    rw [abs_of_nonneg (truncatedSlope_nonneg hh ht)]
    rcases le_total t h with hth|hth
    · exact (truncatedSlope_le hh ht).trans (by linarith)
    rw [truncatedSlope_tail hh hth]
    exact sub_le_self _ (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr ht))
  rcases le_total 0 x with h0|h0
  · exact hu x h0
  · simpa only [truncatedSlope_neg, abs_neg] using hu (-x) (neg_nonneg.mpr h0)

theorem hasDerivAt_truncatedSlope (hh : 0 < h) (x : ℝ) :
    HasDerivAt (truncatedSlope h) (truncatedCurvature h x) x := by
  have hc := continuous_truncatedCurvature hh
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem continuous_truncatedSlope (hh : 0 < h) : Continuous (truncatedSlope h) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_truncatedSlope hh x).continuousAt

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
