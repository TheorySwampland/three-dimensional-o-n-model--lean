module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Mass
import Mathlib.Tactic

/-! Truncate the inverse before integrating. On the outer half of each
disk the truncated weight is at most twice the reciprocal radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r F G : X → ℝ}
    {h A M a : ℝ}

def clipped (r F : X → ℝ) (M : ℝ) (x : X) := min M (r x)⁻¹ * F x

namespace Input

variable (u : Input μ r F G h A) (hM : 0 ≤ M)
include u hM

theorem clipped_nonneg : ∀ᵐ x ∂μ, 0 ≤ clipped r F M x := by
  filter_upwards [u.radius,u.left] with x hr hf
  exact mul_nonneg (le_min hM (inv_nonneg.mpr hr)) hf

omit hM in
theorem clipped_le : clipped r F M ≤ᵐ[μ] fun x => M * F x :=
  u.left.mono fun _ hx => mul_le_mul_of_nonneg_right (min_le_left _ _) hx

theorem integrable_clipped : Integrable (clipped r F M) μ := by
  have hm := (measurable_const (a := M)).min u.measurable.inv
  refine (u.first.const_mul M).mono' (hm.aestronglyMeasurable.mul
    u.first.aestronglyMeasurable) ?_
  filter_upwards [u.clipped_nonneg hM,u.clipped_le (M := M)] with x hp hx
  exact (Real.norm_of_nonneg hp).trans_le hx

theorem clipped_disk :
    (∫ x in {x | r x ≤ a}, clipped r F M x ∂μ) ≤ M * ∫ x in {x | r x ≤ a}, F x ∂μ := by
  rw [← integral_const_mul]
  exact setIntegral_mono_ae (u.integrable_clipped hM).integrableOn
    (u.first.const_mul M).integrableOn (u.clipped_le (M := M))

theorem half_disk (ha : 0 < a) :
    (∫ x in {x | r x ≤ a}, clipped r F M x ∂μ) ≤
      (∫ x in {x | r x ≤ a/2}, clipped r F M x ∂μ) +
      2/a * ∫ x in {x | r x ≤ a}, F x ∂μ := by
  let D := {x | r x ≤ a/2}
  have hm : MeasurableSet D := measurableSet_le u.measurable measurable_const
  have hi := u.integrable_clipped hM
  have hf := u.first.const_mul (2/a)
  have he : clipped r F M ≤ᵐ[μ] fun x =>
      D.indicator (clipped r F M) x + 2/a * F x := by
    filter_upwards [u.left] with x hx
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hx)
    rw [indicator_of_notMem h, zero_add]
    have hp : a/2 < r x := lt_of_not_ge h
    have hl := one_div_le_one_div_of_le (half_pos ha) hp.le
    rw [one_div,one_div,inv_div] at hl
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hl) hx
  have hd : {x | r x ≤ a} ∩ D = D :=
    inter_eq_self_of_subset_right fun _ hx => le_trans hx (half_le_self ha.le)
  refine (setIntegral_mono_ae hi.integrableOn
    (((hi.indicator hm).fun_add hf).integrableOn) he).trans_eq ?_
  rw [integral_add (hi.indicator hm).restrict hf.restrict,setIntegral_indicator hm,
    hd,integral_const_mul]

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus
end
