module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

/-! # Arm costs on either side of the retained angular scale

A sixteenth of the trial opening gives a contraction even after both
the arm loss and the fourth-power remainder. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Set Real

variable {ε v A : ℝ}

theorem small_arm (he : ε ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1)
    (hle : v ≤ ε^(1/50:ℝ)) (hA : 0 ≤ A) :
    v^(-1/4:ℝ)*A ≤ ε^(3/200:ℝ)/v*A := by
  refine mul_le_mul_of_nonneg_right ((le_div_iff₀ hv.1).mpr ?_) hA
  rw [← rpow_add_one hv.1.ne']
  refine (rpow_le_rpow hv.1.le hle (by norm_num : (0:ℝ) ≤ -1/4+1)).trans_eq ?_
  rw [← rpow_mul he.1.le,show (1/50:ℝ)*(-1/4+1) = 3/200 by norm_num]

theorem large_arm (he : ε ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) :
    ε^(1/50:ℝ)/v * ((ε^(1/50:ℝ))^(-1/4:ℝ)*A) + (1/4:ℝ)*(ε^(1/50:ℝ))^4*A ≤
      2*(ε^(3/200:ℝ)/v)*A := by
  have hw := rpow_pos_of_pos he.1 (1/50)
  have hu : (ε^(1/50:ℝ))^4 ≤ ε^(3/200:ℝ) := by
    rw [← rpow_mul_natCast he.1.le]
    exact rpow_le_rpow_of_exponent_ge he.1 he.2 (by norm_num)
  have hb : (1/4:ℝ)*(ε^(1/50:ℝ))^4 ≤ ε^(3/200:ℝ)/v :=
    (mul_le_of_le_one_left (pow_nonneg hw.le 4) (by norm_num : (1:ℝ)/4 ≤ 1)).trans
      (hu.trans (le_div_self (rpow_nonneg he.1.le _) hv.1 hv.2))
  rw [← mul_assoc,div_mul_eq_mul_div,mul_comm (ε^(1/50:ℝ)),← rpow_add_one hw.ne',
    ← rpow_mul he.1.le,show (1/50:ℝ)*(-1/4+1) = 3/200 by norm_num,two_mul,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hA)

theorem slope_ratio (hv : v ∈ Ioc (0:ℝ) 1) :
    v^(1/4:ℝ) * (v/16)^(-(1/4):ℝ) ≤ 4 := by
  rw [rpow_neg (div_nonneg hv.1.le (by norm_num)),← div_eq_mul_inv,
    ← div_rpow hv.1.le (div_nonneg hv.1.le (by norm_num)),
    div_div_cancel₀ hv.1.ne']
  refine (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
    (by norm_num : (1:ℝ)/4 ≤ 1/2)).trans ?_
  rw [← sqrt_eq_rpow,sqrt_le_iff]
  norm_num

theorem split_arm (hv : v ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A) :
    v^(1/4:ℝ) * ((v/16)/v*((v/16)^(-1/4:ℝ)*A) + (1/4:ℝ)*(v/16)^4*A) ≤ (1/2:ℝ)*A := by
  have hz : 0 ≤ v/16 := div_nonneg hv.1.le (by norm_num)
  have hu : (v/16)^4 ≤ 1 := pow_le_one₀ hz (by linarith only [hv.2])
  have hb := rpow_le_one hv.1.le hv.2 (by norm_num : (0:ℝ) ≤ 1/4)
  have hx : (v/16)/v = 1/16 := by rw [div_right_comm,div_self hv.1.ne']
  rw [hx,neg_div,mul_add,mul_left_comm (v^(1/4:ℝ)) (1/16),
    ← mul_assoc (v^(1/4:ℝ)),← mul_assoc (v^(1/4:ℝ))]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (slope_ratio hv) hA) (by norm_num : (0:ℝ) ≤ 1/16)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/4) (pow_nonneg hz 4))) hA
  have h₃ := mul_le_mul_of_nonneg_right hu hA
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
end
