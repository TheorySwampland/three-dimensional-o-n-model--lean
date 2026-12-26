module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready.Definition

/-! Charging twice the logarithm of the inverse field leaves exactly a
quadratic remainder. The rejection estimate absorbs the center and log costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready

open Regime (C)

variable {β t : ℝ}

theorem center_le (r : Regime.Small β t) : 1 + C β t ≤ t⁻¹ := by
  have hh : t ≤ 1 := by linarith only [r.half]
  refine (show 1 + C β t ≤ 2 * C β t by linarith only [r.center]).trans (r.growth.trans ?_)
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge r.pos hh (by norm_num)

theorem log_expense (r : Regime.Small β t) :
    Real.exp (-(2 * Real.log t⁻¹)) = t^2 := by
  rw [Real.log_inv, mul_neg, neg_neg, two_mul, Real.exp_add, Real.exp_log r.pos, sq]

theorem payment (hβ : 0 < β) (r : Regime.Small β t) {m x : ℝ} (hm : 0 ≤ m)
    (hx : x ≤ m*t^60) :
    (Fill.cost β * (1+C β t) + 2 * Real.log t⁻¹) * x ≤
      (Fill.cost β + 2) * m * t^2 := by
  have hc := Fill.cost_pos hβ
  have hC := r.center
  have ht := r.pos
  have h₁ : 1 ≤ t⁻¹ := le_trans (by linarith only [hC]) (center_le r)
  have hl := Real.log_nonneg h₁
  have hu : Fill.cost β * (1+C β t) + 2 * Real.log t⁻¹ ≤ (Fill.cost β + 2) * t⁻¹ := by
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (center_le r) hc.le)
      (mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr ht.le)) two_pos.le)
  calc
    _ ≤ (Fill.cost β + 2) * t⁻¹ * (m*t^60) :=
      (mul_le_mul_of_nonneg_left hx (by positivity)).trans
        (mul_le_mul_of_nonneg_right hu (by positivity))
    _ = (Fill.cost β + 2) * m * t^59 := by
      rw [show t^60 = t * t^59 by ring]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le
      (by linarith only [r.half]) (by norm_num)) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ready
end
