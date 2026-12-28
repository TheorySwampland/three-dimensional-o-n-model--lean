module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Reach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the three regions of the insertion to the same
exponential weight. The loss in the closest distance is at most
one half of a power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common

open Critical Cover
open Speed (spacing)

variable {t η κ ε K : ℝ} {d : ℤ} {θ J : ℕ}

private theorem lower_region {u Z : ℝ} (hu : 0 ≤ u) (h : u ≤ Z * Real.exp d)
    (hz : 1 ≤ Z) (hd : Real.exp d ≤ 1) (hp : 0 < η) (hq : η ≤ 1/2) :
    u^η ≤ Z^(1/2:ℝ) * Real.exp (-η * |(d:ℝ)|) := by
  have hd' := Real.exp_le_one_iff.mp hd
  have hZ : 0 < Z := zero_lt_one.trans_le hz
  rw [abs_of_nonpos hd',neg_mul_neg, mul_comm η, Real.exp_mul]
  refine (Real.rpow_le_rpow hu h hp.le).trans ?_
  rw [Real.mul_rpow hZ.le (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hz hq) (by positivity)

theorem near_decay (hj : 4096 ≤ J) (hθ : 2 ≤ θ) (hs : (spacing t).val * θ ≤ 1)
    (hr : reach t d ≤ θ) (hd : Real.exp d ≤ 1)
    (hp : 0 < η) (hq : η ≤ 1/2) (hκ : η ≤ κ) :
    ((4096*(reach t d:ℝ))/↑(J*θ))^κ ≤
      ((spacing t).val * θ)⁻¹^(1/2:ℝ) * Real.exp (-η * |(d:ℝ)|) := by
  have ha : 0 < (spacing t).val := (spacing t).property
  have hθ' : 0 < (θ:ℝ) := by exact_mod_cast (show 0 < θ by omega)
  have hj' : (4096:ℝ) ≤ J := by exact_mod_cast hj
  have hJ : 0 < (J:ℝ) := by linarith
  have h₁ : (4096*(reach t d:ℝ))/↑(J*θ) ≤ (reach t d:ℝ)/θ := by
    rw [Nat.cast_mul, div_le_div_iff₀ (by positivity) hθ']
    rw [mul_assoc, mul_left_comm (reach t d:ℝ)]
    exact mul_le_mul_of_nonneg_right hj' (by positivity)
  have h₂ : (reach t d:ℝ)/θ ≤ 1 := (div_le_one hθ').mpr (by exact_mod_cast hr)
  refine (Real.rpow_le_rpow_of_exponent_ge' (by positivity) (h₁.trans h₂) hp.le hκ).trans ?_
  refine lower_region (by positivity) (h₁.trans ?_) (one_le_inv₀ (by positivity) |>.mpr hs) hd hp hq
  rw [inv_mul_eq_div,div_le_div_iff₀ hθ' (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (reach_upper t d) hθ'.le,
    mul_pos (Real.exp_pos d) hθ']

theorem middle_decay (hθ : 2 ≤ θ) (hs : (spacing t).val * θ ≤ 1)
    (hr : θ ≤ reach t d) (hk : 1 ≤ K) (hd : Real.exp d ≤ 10000*K)
    (hp : 0 < η) (hq : η ≤ 1/2) :
    1 ≤ 10000*K * (((spacing t).val * θ)⁻¹^(1/2:ℝ) * Real.exp (-η * |(d:ℝ)|)) := by
  have ha : 0 < (spacing t).val := (spacing t).property
  have hθ' : 0 < (θ:ℝ) := by exact_mod_cast (show 0 < θ by omega)
  have hZ : 1 ≤ ((spacing t).val * θ)⁻¹ := (one_le_inv₀ (by positivity)).mpr hs
  rcases le_total (Real.exp d) 1 with hl|hl
  · have he : 1 ≤ ((spacing t).val * θ)⁻¹ * Real.exp d := by
      rw [inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact (mul_le_mul_of_nonneg_left (show (θ:ℝ) ≤ reach t d by exact_mod_cast hr)
        ha.le).trans ((reach_upper t d).trans (by linarith [Real.exp_pos d]))
    exact one_le_mul_of_one_le_of_one_le (by linarith)
      ((Real.one_rpow η).symm.trans_le (lower_region zero_le_one he hZ hl hp hq))
  have hv := Real.one_le_exp_iff.mp hl
  rw [abs_of_nonneg hv,neg_mul,Real.exp_neg,← mul_assoc,← div_eq_mul_inv,
    one_le_div (Real.exp_pos _)]
  have h₁ := Real.exp_le_exp.mpr (mul_le_of_le_one_left hv (show η ≤ 1 by linarith))
  exact (h₁.trans hd).trans (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow hZ (by norm_num)))

theorem far_decay {Z : ℝ} (hz : 1 ≤ Z) (hk : 1 ≤ K)
    (hd : 10000*K ≤ Real.exp d) (hq : η ≤ 1/2) (hε : 0 < ε) :
    (K / Real.exp d)^(1+ε) ≤ K * (Z^(1/2:ℝ) * Real.exp (-η * |(d:ℝ)|)) := by
  have hv := Real.one_le_exp_iff.mp (show 1 ≤ Real.exp d by linarith)
  have hK : 0 < K := zero_lt_one.trans_le hk
  refine (Real.rpow_le_rpow_of_exponent_ge (by positivity)
    ((div_le_one (Real.exp_pos _)).mpr (by linarith)) (show 1 ≤ 1+ε by linarith)).trans ?_
  rw [Real.rpow_one,div_eq_mul_inv,← Real.exp_neg,abs_of_nonneg hv]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  have ht := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_left hv (show η ≤ 1 by linarith)))
  rw [neg_mul]
  exact ht.trans (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hz (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Common
