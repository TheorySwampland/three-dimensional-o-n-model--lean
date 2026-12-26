module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside.Estimate
import Mathlib.Tactic

/-! At the logarithmic cutoff the local Gaussian remainder is
smaller than every fixed power of the tilt. In particular the
cubic error in oneaxis/branch.md, (6), is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside

open MeasureTheory Finset
open Four.Stream
open scoped ENNReal

open Filter Set
open scoped Topology

variable {β : ℝ}

theorem eventually_large (B : ℝ) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, B ≤ Real.log (2 / v) := by
  have hu : ∀ᶠ v : ℝ in 𝓝 0, v < 2 / Real.exp B :=
    gt_mem_nhds (by positivity)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hu] with v hv hv'
  change 0 < v at hv
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hv, mul_comm]
  exact ((lt_div_iff₀ (Real.exp_pos B)).mp hv').le

theorem eventually_pow (hβ : 0 < β) (B : ℝ) (m : ℕ) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, B * Real.exp (-(decay β) * Real.log (2 / v) ^ 2) ≤ v ^ m := by
  filter_upwards [self_mem_nhdsWithin, eventually_large 1,
    eventually_large ((|B| + m) / decay β)] with v hv h₁ h₂
  change 0 < v at hv
  let L := Real.log (2 / v)
  have hL : 1 ≤ L := h₁
  have ht : |B| + m ≤ L * decay β := (div_le_iff₀ (decay_pos hβ)).mp h₂
  have he : |B| + -(decay β) * L ^ 2 ≤ (m : ℝ) * (-L) := by
    nlinarith only [mul_le_mul_of_nonneg_right ht (zero_le_one.trans hL),
      le_mul_of_one_le_right (abs_nonneg B) hL]
  have hg : B ≤ Real.exp |B| := by
    linarith only [le_abs_self B, Real.add_one_le_exp |B|]
  refine (mul_le_mul_of_nonneg_right hg (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_natCast_mul, Real.exp_neg, Real.exp_log (by positivity : 0 < 2 / v), inv_div]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem eventually_le (hβ : 0 < β) (B : ℝ) :
    ∀ᶠ v : ℝ in 𝓝[>] 0, B * Real.exp (-(decay β) * Real.log (2 / v) ^ 2) ≤ v ^ 3 :=
  eventually_pow hβ B 3

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Outside
end
