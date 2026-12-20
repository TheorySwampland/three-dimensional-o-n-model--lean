module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Coefficient
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Local uniform convergence of the radial series and continuity of
the gain, continuity/star.md, lines 15–24 and 42. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

variable {n : ℕ}

theorem continuous_part (hn : 0 < n) : Continuous (part n) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h : ContinuousOn (part n) {x : ℝ | |x| < |t| + 1} := by
    refine continuousOn_tsum (f := fun k x => coeff n k * x^k)
      (fun k => (continuous_const.mul (continuous_id.pow k)).continuousOn)
      (coeff_summable hn (|t| + 1)) ?_
    intro k x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (coeff_pos hn _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x)
      (show |x| < |t| + 1 from hx).le _) (coeff_pos hn k).le
  exact h.continuousAt (continuous_abs.continuousAt.preimage_mem_nhds
    (Iio_mem_nhds (lt_add_one |t|)))

theorem continuousAt_gain (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) : ContinuousAt (gain n) t :=
  (continuous_part (Nat.add_pos_left hn 2)).continuousAt.div
    (continuousAt_const.mul (continuous_part hn).continuousAt)
    (mul_pos (Nat.cast_pos.mpr hn) (part_pos hn ht)).ne'

theorem part_le_exp (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) : part n t ≤ Real.exp t := by
  have he : HasSum (fun k : ℕ => t^k / (k.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  refine hasSum_le (fun k => ?_) (coeff_summable hn t).hasSum he
  exact (mul_le_mul_of_nonneg_right (coeff_le hn k) (pow_nonneg ht k)).trans_eq
    (by rw [div_mul_eq_mul_div, one_mul])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
