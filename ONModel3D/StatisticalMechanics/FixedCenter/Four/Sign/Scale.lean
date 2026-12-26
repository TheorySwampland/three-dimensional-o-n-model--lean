module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Input
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Absorb both column losses in the small power used for the large
magnetization range. The cutoff applies only to the second endpoint. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Filter
open scoped Topology

def Small (t : ℝ) : Prop := 0 < t ∧ constant * (1 + 10 * |Real.log t|) ^ 2 ≤ Upper.slack t

theorem eventually_small : ∀ᶠ t : ℝ in 𝓝[>] 0, Small t := by
  have hp : (0 : ℝ) < 0.00005 := by norm_num
  have h1 := Five.Schedule.pow_zero hp
  have h2 := (tendsto_log_mul_rpow_nhdsGT_zero hp).abs.const_mul 10
  have ht := ((h1.add h2).pow 2).const_mul constant
  simp only [abs_zero, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
  filter_upwards [self_mem_nhdsWithin, ht.eventually_le_const zero_lt_one] with t h hsmall
  change 0 < t at h
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h _)] at hsmall
  refine ⟨h, ?_⟩
  rw [Upper.slack, Real.rpow_neg h.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos h _),
    show (0.0001 : ℝ) = 0.00005 + 0.00005 by norm_num, Real.rpow_add h]
  exact le_trans (le_of_eq (by ring)) hsmall

theorem Small.bounds {t m : ℝ} (ht : Small t) (hm : t ^ 10 ≤ m) (hm1 : m ≤ 1) :
    constant * (1 + Real.log (1 / m)) ^ 2 ≤ Upper.slack t ∧
      4 * (1 + Real.log (1 / m)) ≤ Upper.slack t := by
  have hp := (pow_pos ht.1 10).trans_le hm
  have hn : 0 ≤ Real.log (1 / m) := Real.log_nonneg ((le_div_iff₀ hp).mpr (by simpa using hm1))
  have hl : Real.log (1 / m) ≤ 10 * |Real.log t| := by
    have h := Real.log_le_log (pow_pos ht.1 _) hm
    rw [Real.log_pow] at h
    rw [one_div, Real.log_inv]
    norm_num at h
    linarith only [h, neg_le_abs (Real.log t)]
  have hc := constant_pos
  have hu : constant * (1 + Real.log (1 / m)) ^ 2 ≤ Upper.slack t := by
    refine le_trans ?_ ht.2
    gcongr
  refine ⟨hu, le_trans ?_ hu⟩
  unfold constant
  nlinarith only [hn, sq_nonneg (Real.log (1 / m))]

theorem sqrt_add {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    Real.sqrt (x ^ 2 + y) ≤ x + Real.sqrt y := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith only [(Real.sqrt_le_iff.mp (le_refl (Real.sqrt y))).2, mul_nonneg hx (Real.sqrt_nonneg y)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
