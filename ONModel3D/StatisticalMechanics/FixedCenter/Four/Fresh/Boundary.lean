module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Buffer.LogPower
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic

/-! The fourth logarithmic moment of a planar radius under Haar
measure reduces to an integrable singularity at the boundary of
the transverse unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh

open MeasureTheory Finset
open Four.Stream
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ENNReal

open Set

def radial (r : ℝ) : ℝ := Real.log (Real.sqrt (1 - r ^ 2)) ^ 4

theorem measurable_radial : Measurable radial := by unfold radial; fun_prop

private theorem inverse_integrable :
    IntegrableOn (fun r : ℝ => (1 - r) ^ (-(1/2) : ℝ)) (Ioo 0 1) := by
  have he : IntervalIntegrable (fun r : ℝ => r ^ (-(1/2) : ℝ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr (by norm_num))
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ?_
  simpa only [sub_self, sub_zero] using (he.comp_sub_left 1).symm

theorem radial_bound {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    radial r ≤ (2 + (1 - r) ^ (-(1/2) : ℝ)) * 24 := by
  have hr0 : 0 < 1 - r := sub_pos.mpr hr.2
  have h1 : 1 - r ≤ 1 - r ^ 2 := sub_le_sub_left
    (by rw [sq]; exact mul_le_of_le_one_left hr.1.le hr.2.le) _
  have h2 := Real.sqrt_le_sqrt h1
  have hp := Real.sqrt_pos.mpr hr0
  have hu : Real.sqrt (1 - r ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have h := Buffer.log_le 4 _ (Real.sqrt_nonneg (1 - r ^ 2))
  rw [Even.pow_abs (by decide : Even 4), Real.rpow_one, Real.rpow_neg_one] at h
  rw [Real.rpow_neg hr0.le, ← Real.sqrt_eq_rpow]
  unfold radial
  norm_num [Nat.factorial] at h
  linarith only [h, hu, inv_anti₀ hp h2]

theorem integrable_radial (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n • radial r) (Ioo 0 1) := by
  have hi : Integrable (fun r : ℝ => (2 + (1-r) ^ (-(1/2) : ℝ)) * 24)
      (volume.restrict (Ioo 0 1)) :=
    ((integrable_const 2).fun_add inverse_integrable).mul_const _
  apply hi.mono' (by exact ((measurable_id.pow_const n).smul measurable_radial).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have hp : 0 ≤ radial r := by unfold radial; positivity
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le n) hp)]
  exact (mul_le_of_le_one_left hp (pow_le_one₀ hr.1.le hr.2.le)).trans (radial_bound hr)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fresh
end
