module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Scale

/-! The full-table row sum leaves one exponential per site. The same
logarithmic estimate used for the column bounds absorbs this error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost

open Filter
open scoped Topology
open Upper (slack)

theorem exp_le {u : ℝ} (hu : Sign.Small u) (hu₁ : u ≤ 1) :
    2 * Real.exp (-(slack u)/2) ≤ u^10 := by
  have hp := pow_pos hu.1 10
  have hl := (hu.bounds (le_refl (u^10)) (pow_le_one₀ hu.1.le hu₁)).2
  rw [one_div, Real.log_inv] at hl
  have hk := Real.log_nonpos hp.le (pow_le_one₀ hu.1.le hu₁)
  calc
    _ ≤ Real.exp 1 * Real.exp (-(slack u)/2) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le
    _ ≤ Real.exp (Real.log (u^10)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [hl, hk]
    _ = _ := Real.exp_log hp

theorem slack_large (C : ℝ) : ∀ᶠ u in 𝓝[>] (0 : ℝ), C ≤ slack u :=
  (tendsto_rpow_neg_nhdsGT_zero (by norm_num : (-0.0001 : ℝ) < 0)).eventually
    (eventually_ge_atTop _)

theorem small_tail {u t M n : ℝ} (hu : Sign.Small u) (hu₁ : u ≤ 1)
    (ht₁ : t ≤ 1) (hM : 0 ≤ M) (hM₁ : M ≤ 1) (hn : 0 ≤ n) :
    (t+1)*M*Real.exp (-(slack u)/2)*n ≤ u^10*n := by
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (exp_le hu hu₁)) hn
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
    (show t+1 ≤ 2 by linarith only [ht₁]) hM).trans (by linarith only [hM₁]))
      (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Cost
end
