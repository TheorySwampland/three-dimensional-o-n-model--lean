module

public import ONModel3D.StatisticalMechanics.Cylinder.ZeroMode.Density
import Mathlib.Tactic

/-! A wider Gaussian has a slower tail, giving the required fourth-moment bound by a pointwise comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode

open MeasureTheory Rotor Restriction
open scoped Matrix Topology NNReal ENNReal

variable {N : ℕ+} {ρ : ℝ} {r R : ℕ}

open Real

theorem density_le (hρ : 0 < ρ) (hr : 0 < r) (hR : r ≤ R) (z : Field N) :
    amplitude ρ r z ^ 2 ≤ (R:ℝ) ^ Shape.d N * amplitude ρ R z ^ 2 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hR' : (r:ℝ) ≤ R := by exact_mod_cast hR
  have hR0 := hr.trans_le hR
  have he : 2 * ρ / (π * r) ≤ (R:ℝ) * (2 * ρ / (π * R)) := by
    rw [show (R:ℝ) * (2 * ρ / (π * R)) = 2 * ρ / π by field_simp]
    exact div_le_div_of_nonneg_left (by positivity) pi_pos
      (le_mul_of_one_le_right pi_pos.le hr')
  rw [amplitude_sq hρ hr, amplitude_sq hρ hR0, ← mul_assoc,
    ← Real.mul_rpow (Nat.cast_nonneg _) (by positivity)]
  refine mul_le_mul (Real.rpow_le_rpow (by positivity) he (Shape.d_nonneg N)) ?_
    (Real.exp_pos _).le (by positivity)
  rw [Real.exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hR'

theorem ratio_le (hρ : 0 < ρ) (hr : 0 < r) (hR : r ≤ R) (z : Field N) :
    amplitude ρ r z ^ 4 / amplitude ρ R z ^ 2 ≤
      (R:ℝ) ^ Shape.d N * amplitude ρ r z ^ 2 := by
  rw [div_le_iff₀ (pow_pos (amplitude_pos hρ (hr.trans_le hR) z) 2),
    show amplitude ρ r z ^ 4 = amplitude ρ r z ^ 2 * amplitude ρ r z ^ 2 by ring,
    mul_right_comm]
  exact mul_le_mul_of_nonneg_right (density_le hρ hr hR z) (sq_nonneg _)

theorem integrable_ratio (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : r ≤ R) :
    Integrable (fun z : Field N => amplitude ρ r z ^ 4 / amplitude ρ R z ^ 2) := by
  have hm := ((continuous_amplitude N ρ r).pow 4).div ((continuous_amplitude N ρ R).pow 2)
    (fun z => (pow_pos (amplitude_pos hρ (hr.trans_le hR) z) _).ne')
  refine ((integrable_square N hρ hr).const_mul ((R:ℝ) ^ Shape.d N)).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact ratio_le hρ hr hR z

theorem bound (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hR : r ≤ R) :
    (∫ z : Field N, amplitude ρ r z ^ 4 / amplitude ρ R z ^ 2) ≤ (R:ℝ) ^ Shape.d N := by
  refine (integral_mono (integrable_ratio N hρ hr hR)
    ((integrable_square N hρ hr).const_mul _) (ratio_le hρ hr hR)).trans_eq ?_
  rw [integral_const_mul, integral_square N hρ hr, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.ZeroMode
end
