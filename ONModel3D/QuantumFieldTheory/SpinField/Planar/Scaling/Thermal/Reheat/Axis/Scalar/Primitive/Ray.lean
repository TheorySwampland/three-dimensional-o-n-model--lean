module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! The positive Euclidean time ray has an integrable fourth-order
tail. Its derivative recovers the original vacuum vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Filter MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : ℝ → E} {C t : ℝ}

def ray (V : ℝ → E) (t : ℝ) : E := (3:ℝ) • ∫ r in Ioi t, V r

private theorem ray_weight_ae (C : ℝ) (ht : 0 < t) :
    (fun r => C * (r^4)⁻¹) =ᵐ[volume.restrict (Ioi t)] (fun r => C * r^(-4:ℝ)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.rpow_neg (ht.trans hr).le, Real.rpow_ofNat]

theorem ray_weight_integrable (C : ℝ) (ht : 0 < t) :
    IntegrableOn (fun r => C * (r^4)⁻¹) (Ioi t) :=
  ((integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) ht).const_mul C).congr
    (ray_weight_ae C ht).symm

omit [NormedSpace ℝ E] in
theorem ray_integrable (hc : ContinuousOn V (Ioi 0))
    (hb : ∀ t > 0, ‖V t‖ ≤ C * (t^4)⁻¹) (ht : 0 < t) :
    IntegrableOn V (Ioi t) := by
  refine (ray_weight_integrable C ht).mono'
    ((hc.mono (Ioi_subset_Ioi ht.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact hb r (ht.trans hr)

theorem ray_bound (hb : ∀ t > 0, ‖V t‖ ≤ C * (t^4)⁻¹) (ht : 0 < t) :
    ‖ray V t‖ ≤ C * (t^3)⁻¹ := by
  have he : ∀ᵐ r ∂volume.restrict (Ioi t), ‖V r‖ ≤ C * (r^4)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hb r (ht.trans hr)
  rw [ray, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (ray_weight_integrable C ht) he) (by norm_num)).trans_eq ?_
  rw [integral_congr_ae (ray_weight_ae C ht), integral_const_mul,
    integral_Ioi_rpow_of_lt (a := -4) (by norm_num) ht,
    show (-4:ℝ)+1 = -3 by norm_num, Real.rpow_neg ht.le, Real.rpow_ofNat]
  ring

theorem ray_hasDerivAt [CompleteSpace E] (hc : ContinuousOn V (Ioi 0))
    (hb : ∀ t > 0, ‖V t‖ ≤ C * (t^4)⁻¹) (ht : 0 < t) :
    HasDerivAt (ray V) ((-3:ℝ) • V t) t := by
  have hmem : Ioi (0:ℝ) ∈ 𝓝 t := isOpen_Ioi.mem_nhds ht
  have hcont : ContinuousAt V t := (hc t ht).continuousAt hmem
  have hd := intervalIntegral.integral_hasDerivAt_right (a := t) IntervalIntegrable.refl
    (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hc t ht) hcont
  have he : (fun x => ∫ r in Ioi x, V r) =ᶠ[𝓝 t]
      fun x => (∫ r in Ioi t, V r) - ∫ r in t..x, V r := by
    filter_upwards [hmem] with x hx
    rw [← intervalIntegral.integral_interval_add_Ioi (ray_integrable hc hb ht)
      (ray_integrable hc hb hx), add_sub_cancel_left]
  have h := (hd.const_sub (∫ r in Ioi t, V r)).congr_of_eventuallyEq he
  change HasDerivAt ((3:ℝ) • (fun x => ∫ r in Ioi x, V r)) ((-3:ℝ) • V t) t
  simpa only [smul_neg, neg_smul] using h.const_smul (3:ℝ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
