module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf.Length

/-! The scalar lower bound used in the pressure balance. The large-slope
regime absorbs the exponentially small error before the slope is squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf

open Finset
open Five.Angular (F Z)
open Moderate.Exchange (tableGain)

variable {V E : Type}

private theorem small_error {d : ℝ} (hd : (512:ℝ)^4 ≤ d) :
    20 * Real.exp (-Real.sqrt d) ≤ 1/512 := by
  have hr : (512:ℝ)^2 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) (by linarith only [hd]), ← pow_mul]
    exact hd
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  linarith only [hr, Real.add_one_le_exp (Real.sqrt d)]

theorem strong_square {x y d : ℝ} (hd : (512:ℝ)^4 ≤ d) (hy : 0 ≤ y) (hxy : y ≤ x)
    (h : 1/256 * min x d - 20 * Real.exp (-Real.sqrt d) ≤ x - y) :
    x * min x d / 512 - 20 * Real.exp (-Real.sqrt d) ≤ x^2 - y^2 := by
  have hx := hy.trans hxy
  have hm : 0 ≤ min x d := le_min hx (by linarith only [hd])
  have hh : x * (x-y) ≤ x^2 - y^2 := by
    linarith only [mul_nonneg hy (sub_nonneg.mpr hxy)]
  refine le_trans ?_ hh
  rcases _root_.le_total x 1 with h₁ | h₁
  · linarith only [mul_le_mul_of_nonneg_left h hx, mul_nonneg hx hm,
      mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-Real.sqrt d)).le]
  · have hi : 1 ≤ min x d := le_min h₁ (by linarith only [hd])
    have he : min x d / 512 ≤ x-y := by linarith only [h, hi, small_error hd]
    linarith only [mul_le_mul_of_nonneg_left he hx, Real.exp_pos (-Real.sqrt d)]

private theorem lower_root {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hle : b⁻¹ ≤ 2*d) : 1 / (2*Real.sqrt b) ≤ Real.sqrt d := by
  have hu := (inv_le_iff_one_le_mul₀ hb).mp hle
  apply (Real.le_sqrt (by positivity) hd.le).mpr
  rw [div_pow, mul_pow, Real.sq_sqrt hb.le, div_le_iff₀ (by positivity)]
  linarith only [hu]

theorem saving {x y d r b : ℝ} (hd : (512:ℝ)^4 ≤ d)
    (hr : 0 < r) (hr' : r ≤ 2) (hb : 0 < b) (hle : b⁻¹ ≤ 2*d)
    (hy : 0 ≤ y) (hxy : y ≤ x)
    (h : 1/256 * min x d - 20 * Real.exp (-Real.sqrt d) ≤ x - y) :
    x * min x b⁻¹ / 8192 - 3 * Real.exp (-(1 / (2*Real.sqrt b))) ≤
      (x^2 - y^2) / (2*r^2) := by
  have hx := hy.trans hxy
  have hd₀ : 0 < d := by linarith only [hd]
  have h₁ : min x b⁻¹ ≤ 2 * min x d := by
    rw [mul_min_of_nonneg _ _ zero_le_two]
    exact le_min ((min_le_left _ _).trans (by linarith only [hx])) ((min_le_right _ _).trans hle)
  have h₂ := Real.exp_le_exp.mpr (neg_le_neg (lower_root hb hd₀ hle))
  have h₃ : 2*r^2 ≤ 8 := by nlinarith only [hr,hr']
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (sub_nonneg.mpr (pow_le_pow_left₀ hy hxy 2)) (by positivity) h₃)
  linarith only [strong_square hd hy hxy h, mul_le_mul_of_nonneg_left h₁ hx,
    h₂, Real.exp_pos (-Real.sqrt d)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Leaf
end
