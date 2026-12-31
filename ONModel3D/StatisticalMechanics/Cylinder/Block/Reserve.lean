module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Absorb the number of dyadic scales into a small power of the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

def slope := 3 / ((2 : ℝ) ^ (1/80 : ℝ) - 1)

theorem slope_pos : 0 < slope :=
  div_pos (by norm_num) (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num)))

def reserve (r l k : ℝ) :=
  6*r + 1 + slope * (l ^ (1/80:ℝ) - k ^ (1/80:ℝ))

def coefficient (r : ℝ) := 6*r + 2 + slope

variable {r l k : ℝ}

theorem coefficient_pos (hr : 0 ≤ r) : 0 < coefficient r :=
  add_pos (by positivity) slope_pos

theorem reserve_step (hk : 1 ≤ k) (r l : ℝ) :
    3 + reserve r l (2*k) ≤ reserve r l k := by
  have hp : 0 < (2:ℝ) ^ (1/80:ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by norm_num))
  have h : slope * ((2:ℝ) ^ (1/80:ℝ) - 1) = 3 := div_mul_cancel₀ _ hp.ne'
  have h' := congrArg (fun x => x * k ^ (1/80:ℝ)) h
  rw [reserve, reserve, Real.mul_rpow (by norm_num) (zero_le_one.trans hk)]
  linarith only [h', Real.one_le_rpow hk (by norm_num : (0:ℝ) ≤ 1/80)]

theorem reserve_last (hr : 0 ≤ r) (hk : 0 < k) (hl : k ≤ l) (hd : l ≤ 2*k) :
    3 * (r*l) / k + 1 ≤ reserve r l k := by
  have h : 3 * (r*l) / k ≤ 6*r := by
    rw [div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_left hd hr]
  exact (add_le_add_left h _).trans (le_add_of_nonneg_right
    (mul_nonneg slope_pos.le (sub_nonneg.mpr (Real.rpow_le_rpow hk.le hl (by norm_num)))))

theorem reserve_first (hr : 0 ≤ r) (hl : 1 ≤ l) :
    1 + reserve r l 1 ≤ coefficient r * l ^ (1/80:ℝ) := by
  rw [reserve, Real.one_rpow, coefficient]
  have h := mul_le_mul_of_nonneg_left
    (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/80)) (by positivity : 0 ≤ 6*r + 2)
  linarith only [h,slope_pos]

theorem side_le (hl : 1 ≤ l) (hk : k ≤ l ^ (9/10:ℝ)) : k ≤ l ^ (37/40:ℝ) :=
  hk.trans (Real.rpow_le_rpow_of_exponent_le hl (by norm_num))

theorem absorb (hl : 0 < l) (hk : k ≤ l ^ (37/40:ℝ)) :
    (l ^ (1/80:ℝ)) ^ 2 * k ≤ l ^ (19/20:ℝ) := by
  refine (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hl.le, ← Real.rpow_add hl]
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
end
