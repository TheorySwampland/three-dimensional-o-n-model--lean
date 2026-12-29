module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Angle.Reading
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The first limit decreases the frozen angle to the current angle.
The second lets the two horizontal truncations recede. Both limits
use one-sided exhaustion and a bound independent of the truncations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle

open MeasureTheory Filter Real Set
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Shoulder.Corner

open Incidence (J)

variable {S : Finset Sweep.Site → ℝ} {M b N T A B s t l : ℝ}

theorem slope_mono (hb : b ∈ Ioc (0:ℝ) (1/100)) (hs : 1/10 ≤ s)
    (hst : s ≤ t) (ht : t ≤ 1/5) : tan (s-b) ≤ tan (t-b) := by
  apply strictMonoOn_tan.monotoneOn _ _ (sub_le_sub_right hst b)
  · exact ⟨by linarith only [hb.2,hs,pi_gt_three],by linarith only [hb.1,hst,ht,pi_gt_three]⟩
  exact ⟨by linarith only [hb.2,hs,hst,pi_gt_three],by linarith only [hb.1,ht,pi_gt_three]⟩

private theorem slope_limit (hb : b ∈ Ioc (0:ℝ) (1/100)) (ht : t ∈ Ioo (1/10:ℝ) (1/5)) :
    Tendsto (fun s => tan (s-b)) (𝓝[≥] t) (𝓝[≥] (tan (t-b))) := by
  have hc := cos_pos_of_mem_Ioo (show t-b ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hb.2,ht.1,pi_gt_three],by linarith only [hb.1,ht.2,pi_gt_three]⟩)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact (continuousAt_tan.mpr hc.ne').tendsto.comp
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const b)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.2)]
    with s hs hu
  exact slope_mono hb ht.1.le hs (show s < 1/5 from hu).le

theorem row_right (hs : StripEntropy S M) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (N T A B : ℝ) (t : ℝ) (ht : t ∈ Ioo (1/10:ℝ) (1/5)) :
    Tendsto (fun s => row S b N T A B s t) (𝓝[≥] t) (𝓝 (row S b N T A B t t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => N * (M+M))
    (Eventually.of_forall fun _ => (density_slice S _ _ _ _ _ _ _).aestronglyMeasurable)
    ?_ (integrableOn_const measure_Ioo_lt_top.ne) ?_
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact density_bound hs.site b T A B s t hl
  refine Eventually.of_forall fun l => ?_
  have h (r : ℝ) := (Pose.right hs (Path.bend_profile T b N t).1 T T r (Path.ray t l)
    (tan (t-b))).comp (slope_limit hb ht)
  exact ((h A).sub (h B)).const_mul l

theorem row_limit (hs : StripEntropy S M) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (hA : 0 < A) (hB : 0 < B) (N : ℝ) (ht : t ∈ Icc (1/10:ℝ) (1/5)) :
    Tendsto (fun T => row S b N T A B t t) atTop
      (𝓝 (∫ l in Ioo 0 N, l * (Pose.H S b A N t l - Pose.H S b B N t l))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => N * (M+M))
    (Eventually.of_forall fun _ => (density_slice S _ _ _ _ _ _ _).aestronglyMeasurable)
    ?_ (integrableOn_const measure_Ioo_lt_top.ne) ?_
  · refine Eventually.of_forall fun T => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    exact density_bound hs.site b T A B t t hl
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
  exact ((Pose.finite_limit hs hb ht hA hl).sub (Pose.finite_limit hs hb ht hB hl)).const_mul l

theorem integral_limit (hs : StripEntropy S M) (hb : b ∈ Ioc (0:ℝ) (1/100))
    (hA : 0 < A) (hB : 0 < B) (N : ℝ) :
    Tendsto (fun T => ∫ t in Ioo (1/10:ℝ) (1/5), row S b N T A B t t) atTop
      (𝓝 (∫ t in Ioo (1/10:ℝ) (1/5), ∫ l in Ioo 0 N,
        l * (Pose.H S b A N t l - Pose.H S b B N t l))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ _ in Ioo (0:ℝ) N, N * (M+M))
    (Eventually.of_forall fun T =>
      (measurable_row S b N T A B measurable_id').aestronglyMeasurable)
    (Eventually.of_forall fun T => Eventually.of_forall fun t => ?_)
    (integrableOn_const measure_Ioo_lt_top.ne) ?_
  · rw [Real.norm_eq_abs]
    exact row_bound hs.site _ _ _ _ _ _ _
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact row_limit hs hb hA hB N (Ioo_subset_Icc_self ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Angle
end
