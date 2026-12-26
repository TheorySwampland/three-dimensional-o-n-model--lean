module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Limit

/-! At the prescribed noise radius the Gaussian remainder is at most the cube of the small parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}

theorem radius_ge (ht : 0 < t) (ht' : t ≤ 1) (hc : 1 ≤ C β t) : t ≤ R β t := by
  rw [R, sqrt_b ht]
  refine le_trans ?_ (le_mul_of_one_le_left (Real.rpow_pos_of_pos ht _).le hc)
  exact (Real.rpow_one t).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge ht ht' (by norm_num))

theorem center_sq (β : ℝ) (hl : 0 ≤ Real.log (2 / t)) :
    96 * Real.log (2 / t) ≤ C β t ^ 2 := by
  rw [C, mul_pow, Real.sq_sqrt hl]
  refine mul_le_mul_of_nonneg_right ?_ hl
  have hd : 0 ≤ Rare.D β := Real.sqrt_nonneg _
  nlinarith only [hd]

theorem gaussian (β : ℝ) (ht : 0 < t) (hl : 0 ≤ Real.log (2 / t)) :
    Real.exp (-(R β t ^ 2 / (32 * b t))) ≤ t ^ 3 := by
  have hb := b_pos ht
  have he : R β t ^ 2 / (32 * b t) = C β t ^ 2 / 32 := by
    rw [R, mul_pow, Real.sq_sqrt hb.le, mul_div_mul_right _ _ hb.ne']
  have hu : -(C β t ^ 2 / 32) ≤ ((3 : ℕ) : ℝ) * (-Real.log (2 / t)) := by
    push_cast
    linarith only [center_sq β hl]
  rw [he]
  refine (Real.exp_le_exp.mpr hu).trans ?_
  rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  exact pow_le_pow_left₀ (by positivity) (half_le_self ht.le) _

theorem cutoff_le (β : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) (hl : 0 ≤ Real.log (2 / t)) :
    2 * Real.exp (-(R β t ^ 2 / (8 * b t))) ≤ 1 / 2 := by
  have hb := b_pos ht
  have he : Real.exp (-(R β t ^ 2 / (8 * b t))) ≤ t ^ 3 := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) (gaussian β ht hl)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hb])
  linarith only [he, pow_le_pow_left₀ ht.le ht' 3]

theorem eta_le (ht : 0 < t) (ht' : t ≤ 1/4096) (hc : 1 ≤ C β t)
    (hl : 0 ≤ Real.log (2 / t)) : Excess.η (b t) (R β t) ≤ t := by
  have hr := radius_ge ht (ht'.trans (by norm_num)) hc
  rw [Excess.η, div_le_iff₀ (ht.trans_le hr)]
  linarith only [gaussian β ht hl, mul_le_mul_of_nonneg_right ht' (sq_nonneg t),
    mul_le_mul_of_nonneg_left hr ht.le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
