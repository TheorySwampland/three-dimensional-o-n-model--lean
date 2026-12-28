module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Pressure
public import UniqueCFT.Entropy.Inner.Parameter

/-! The central part of a finite straight arm. The same quantity is a
masked angular mean, with the two caps counted in the original normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner
open Arm.Slot (charge)
open UniqueCFT.Geometry (Observed)

variable {L M a w r φ : ℝ} {S : Finset Sweep.Site → ℝ}

def core (S : Finset Sweep.Site → ℝ) (a w r : ℝ) :=
  ∫ φ in Ioo a (π-a), capCharge S r w φ

def mask (a : ℝ) := (Ioi a).indicator (fun _ => (1:ℝ))

theorem central_subset (ha : 0 ≤ a) : Ioo a (π-a) ⊆ Ioo 0 π :=
  Ioo_subset_Ioo ha (sub_le_self _ ha)

theorem mask_valid (ha : 0 ≤ a) : Mask (angleMask (mask a)) a := by
  refine angleMask_valid (measurable_const.indicator measurableSet_Ioi) ?_ ?_
  · intro θ _
    by_cases he : θ ∈ Ioi a
    · rw [mask,indicator_of_mem he]
      exact ⟨zero_le_one,le_rfl⟩
    rw [mask,indicator_of_notMem he]
    exact ⟨le_rfl,zero_le_one⟩
  intro θ _
  by_cases he : θ ∈ Ioi a
  · rwa [mask,indicator_of_mem he,sub_self,mul_zero]
  rw [mask,indicator_of_notMem he,sub_zero,mul_one]
  exact le_of_not_gt he

theorem core_mask (S : Finset Sweep.Site → ℝ) (ha : 0 ≤ a) (w r : ℝ) :
    core S a w r = angleMean S r (mask a) w := by
  rw [core,angleMean,← inter_eq_right.mpr (central_subset ha),
    ← setIntegral_indicator measurableSet_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
  have hh : min φ (π-φ) ∈ Ioi a ↔ φ ∈ Ioo a (π-a) := by
    rw [mem_Ioi,lt_min_iff,mem_Ioo]
    exact and_congr_right fun _ => by constructor <;> intro h <;> linarith only [h]
  rw [foldedWeight_eq _ hφ,mask]
  by_cases hi : φ ∈ Ioo a (π-a)
  · rw [indicator_of_mem hi,indicator_of_mem (hh.mpr hi),one_mul]
  rw [indicator_of_notMem hi,indicator_of_notMem (mt hh.mp hi),zero_mul]

theorem core_nonneg (hs : StripEntropy S M) (ha : 0 ≤ a) (hw : 0 ≤ w) (hr : 0 < r) :
    0 ≤ core S a w r :=
  setIntegral_nonneg measurableSet_Ioo fun _ h =>
    capCharge_nonneg hs.submod hs.site hr hw (central_subset ha h)

theorem core_observed (hs : StripEntropy S M) (a w : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : Ω → ℝ} (hr : Observed μ r) : Observed μ (fun x => core S a w (r x)) := by
  have hm : Measurable (fun x : Ω × ℝ => capCharge S (r x.1) w x.2) :=
    measurable_capCharge_params hs (hr.measurable.comp measurable_fst) measurable_const measurable_snd
  refine ⟨hm.stronglyMeasurable.integral_prod_right.measurable,?_⟩
  obtain ⟨B,hB⟩ := (hr.mul hr).bounded
  refine ⟨∫ _ in Ioo a (π-a), B * |2*M|,?_⟩
  filter_upwards [hB] with x hx
  rw [core,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrable_const _)
  filter_upwards with φ
  rw [Real.norm_eq_abs]
  apply (capCharge_abs_le hs.site (r x) w φ).trans
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg (r x))).trans
  exact mul_le_mul_of_nonneg_right (by simpa only [← sq,abs_of_nonneg (sq_nonneg (r x))] using hx)
    (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
