module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Companion

/-! For each fixed retained configuration the conditional
probability that a reading exceeds its scaled companion is at most
the inverse squared scale. This includes zero-norm slices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

theorem chance_bound {I : Type} [Fintype I] (f g : Test I)
    (hg : ∀ x, 0 ≤ g x) {K : ℝ} (hk : 0 < K) :
    (∫ x in {x | K * (‖lift f‖ * g x) < f x}, (g x)^2 ∂prior I) ≤ (K^2)⁻¹ := by
  let D := {x | K * (‖lift f‖ * g x) < f x}
  have hm : MeasurableSet D :=
    measurableSet_lt (measurable_const.mul (measurable_const.mul g.continuous.measurable))
      f.continuous.measurable
  by_cases he : ‖lift f‖ = 0
  · have hz : ⇑(lift f) =ᵐ[prior I] f := ContinuousMap.coeFn_toLp _ _
    rw [norm_eq_zero.mp he] at hz
    have hn : f =ᵐ[prior I] 0 := hz.symm.trans (Lp.coeFn_zero ℝ 2 _)
    rw [← integral_indicator hm]
    refine le_trans (le_of_eq (Eq.trans (integral_congr_ae (g := fun _ => (0:ℝ)) ?_)
      (integral_zero ..))) (by positivity)
    filter_upwards [hn] with x hx
    exact Set.indicator_of_notMem (show x ∉ D by simp [D,hx,he]) _
  have hp := lt_of_le_of_ne (norm_nonneg _) (Ne.symm he)
  have hi : Integrable (fun x => f x ^ 2) (prior I) :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun x => g x ^ 2) (prior I) :=
    (g.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha : (K^2 * ‖lift f‖^2) * (∫ x in D, g x^2 ∂prior I) ≤ ‖lift f‖^2 := by
    refine le_trans ?_ ((setIntegral_le_integral (s := D) hi
      (.of_forall fun _ => sq_nonneg _)).trans_eq (FixedCenter.Large.Projection.norm_lift_sq f).symm)
    rw [← integral_const_mul]
    refine integral_mono_ae (hj.restrict.const_mul _) hi.restrict ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have ht : K * (‖lift f‖ * g x) < f x := hx
    rw [← mul_pow,← mul_pow,mul_assoc]
    exact pow_le_pow_left₀ (mul_nonneg hk.le (mul_nonneg hp.le (hg _))) ht.le _
  refine le_of_mul_le_mul_left (ha.trans_eq ?_) (by positivity : 0 < K^2 * ‖lift f‖^2)
  field_simp

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
