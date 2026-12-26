module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Power

/-! The logarithmic growth in the likelihood estimate is absorbed by either observation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}

theorem likelihood_le {x : ℝ} (hx : 1 ≤ x) : Likelihood.L x (x ^ 2) ≤ 450000 * x ^ 4 := by
  have ha : 1 + x + x ^ 2 ≤ 3 * x ^ 2 := by nlinarith only [hx]
  rw [Likelihood.L]
  linarith only [pow_le_pow_left₀ (by positivity) ha 2]

theorem eventually_hexp (β : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.exp (Likelihood.L (C β t) (C β t ^ 2) * (2 * R β t)) ≤ 2 := by
  have h := ((center_R_zero β 4).const_mul 900000).rexp
  rw [mul_zero, Real.exp_zero] at h
  filter_upwards [h.eventually_le_const one_lt_two,
    (center_top β).eventually_ge_atTop 1] with t ht hc
  have hr : 0 ≤ R β t := by unfold R; positivity
  refine le_trans (Real.exp_le_exp.mpr ?_) ht
  linarith only [mul_le_mul_of_nonneg_right (likelihood_le hc) hr]

theorem eventually_hL (β : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), b t * Likelihood.L (C β t) (C β t ^ 2) ≤ 1 / 2097152 := by
  have h := (center_b_zero β 4).const_mul 450000
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ) < 1 / 2097152),
    (center_top β).eventually_ge_atTop 1, self_mem_nhdsWithin] with t ht hc hp
  have hb := b_pos (show 0 < t from hp)
  exact (mul_le_mul_of_nonneg_left (likelihood_le hc) hb.le).trans
    (le_trans (le_of_eq (by ring)) ht)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
