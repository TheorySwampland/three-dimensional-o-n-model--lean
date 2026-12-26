module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Definition
import Mathlib.Tactic.Positivity

/-! The scalar Young estimate for a bounded nonnegative velocity and a
gradient whose retained part has a moment of order strictly below two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Real

variable {ℓ k v a : ℝ}

theorem power_split (hl : 1 < ℓ) (ha : 0 ≤ a) : a ^ ℓ = a * a ^ (ℓ-1) := by
  have h := rpow_add_of_nonneg ha zero_le_one (sub_nonneg.mpr hl.le)
  simpa only [add_sub_cancel, rpow_one] using h

theorem power_weight (hl : 1 < ℓ) (hk : 1 ≤ k) : k ^ (1-ℓ) ≤ 1 :=
  (rpow_le_rpow_of_exponent_le hk (sub_nonpos.mpr hl.le)).trans_eq (rpow_zero _)

theorem young (hl : 1 < ℓ) (hu : ℓ < 2) (hk : 1 ≤ k)
    (hv : 0 ≤ v) (hv' : v ≤ 2) (ha : 0 ≤ a) :
    v * a ≤ k * v ^ 2 + 2 * k ^ (1-ℓ) * a ^ ℓ := by
  have hk' := zero_lt_one.trans_le hk
  rcases le_total a (k*v) with h | h
  · refine (mul_le_mul_of_nonneg_left h hv).trans ?_
    rw [show v * (k*v) = k * v ^ 2 by ring]
    exact le_add_of_nonneg_right (by positivity)
  have h1 : v ^ (ℓ-1) ≤ k ^ (1-ℓ) * a ^ (ℓ-1) := by
    rw [show 1-ℓ = -(ℓ-1) by ring, rpow_neg hk'.le, le_inv_mul_iff₀ (by positivity), ← mul_rpow hk'.le hv]
    exact rpow_le_rpow (mul_nonneg hk'.le hv) h (sub_nonneg.mpr hl.le)
  have h2 : v ^ (2-ℓ) ≤ 2 :=
    (rpow_le_rpow hv hv' (sub_nonneg.mpr hu.le)).trans
      ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by linarith : 2-ℓ ≤ 1)).trans_eq (rpow_one _))
  have h3 : v ^ (2-ℓ) * v ^ (ℓ-1) = v := by
    rw [← rpow_add_of_nonneg hv (by linarith) (by linarith),
      show 2-ℓ+(ℓ-1) = 1 by ring, rpow_one]
  have h4 := mul_le_mul h2 h1 (by positivity) zero_le_two
  rw [h3] at h4
  refine le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_right h4 ha).trans_eq ?_)
  rw [power_split hl ha]
  ring

theorem linearize {B : ℝ} (hl : 1 < ℓ) (ha : 0 ≤ a) (hb : a ≤ B) :
    a ^ ℓ ≤ B ^ (ℓ-1) * a := by
  rw [power_split hl ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow ha hb (sub_nonneg.mpr hl.le)) ha

theorem inverse_bound {d : ℝ} (hl : 1 < ℓ) (hd : 0 < d) (hd' : d ≤ 1) :
    d⁻¹ ≤ d ^ (-ℓ) :=
  (rpow_neg_one d).symm.trans_le (rpow_le_rpow_of_exponent_ge hd hd' (neg_le_neg hl.le))

theorem inverse_tail {d r : ℝ} (hl : 1 < ℓ) (hr : 0 < r) (hr' : r ≤ 1) (hd : r ≤ d) :
    d⁻¹ ≤ r ^ (-ℓ) := by
  rw [← one_div]
  refine (one_div_le_one_div_of_le hr hd).trans ?_
  rw [one_div]
  exact inverse_bound hl hr hr'

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
