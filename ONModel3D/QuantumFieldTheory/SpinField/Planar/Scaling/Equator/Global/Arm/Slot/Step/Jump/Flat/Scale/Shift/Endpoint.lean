module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Tip
import Mathlib.Tactic.Linarith

/-! Return the terminal error to the original arm coordinate.
The unweighted delay loss has an integrable envelope even before
taking the endpoint limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift

open Set MeasureTheory Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A P N c ε : ℝ}
    {H : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

variable (hs : StripEntropy S M) (he : ExteriorDecay S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (ha : 0 < A) (h : Data S A H E)

include hs he hK hh ha h

theorem Data.tip_bounded (hn : 10*A ≤ N) :
    IntegrableOn (remainder H E N) (Ioi 0) ∧ tip H E N ≤ 4 * Erase.tail S 0 := by
  have hi : IntegrableOn (fun p => 2 * cap S p) (Ioi 0) :=
    (cap_integrable hs he hK hh).const_mul _
  have hj : IntegrableOn (remainder H E N) (Ioi 0) :=
    hi.mono' (h.remainder_measurable N).aestronglyMeasurable (h.dominate hs he ha hn)
  refine ⟨hj,(integral_mono_ae hj hi ?_).trans_eq ?_⟩
  · exact (h.dominate hs he ha hn).mono fun p hp => (le_norm_self _).trans hp
  rw [integral_const_mul,cap_mass,zero_div]
  ring

theorem Data.late (hn : 10*A ≤ N) :
    IntervalIntegrable (residual H E N) volume (N/2) N ∧
      (∫ v in (N/2)..N, |residual H E N v|) = tip H E N := by
  have hn' : 0 < N := by linarith only [ha,hn]
  obtain ⟨hi,_⟩ := h.tip_bounded hs he hK hh ha hn
  have hg : Ioo 0 (N/2) ⊆ Ioi 0 := Ioo_subset_Ioi_self
  have hq : EqOn (remainder H E N) (fun p => |residual H E N (N-p)|) (Ioo 0 (N/2)) := by
    intro p hp
    unfold remainder
    rw [indicator_of_mem hp]
    simp only [residual,sub_sub_cancel]
  have hu := (hi.mono_set hg).congr_fun hq measurableSet_Ioo
  have hm := (intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos hn').le).mpr hu
  have hv := hm.comp_sub_left N
  simp only [sub_zero,sub_half,sub_sub_cancel] at hv
  have ho : IntervalIntegrable (residual H E N) volume (N/2) N := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (half_le_self hn'.le)]
    have hh' := (intervalIntegrable_iff_integrableOn_Ioo_of_le (half_le_self hn'.le)).mp hv.symm
    have hmeas : Measurable (residual H E N) :=
      h.measurable_residual.comp (measurable_const.prodMk measurable_id')
    exact hh'.mono' hmeas.aestronglyMeasurable (.of_forall fun x => (Real.norm_eq_abs _).le)
  refine ⟨ho,?_⟩
  have ht := intervalIntegral.integral_comp_sub_left (a := 0) (b := N/2)
    (fun x => |residual H E N x|) N
  rw [sub_zero,sub_half,intervalIntegral.integral_of_le (half_pos hn').le] at ht
  rw [← ht,← setIntegral_congr_set Ioo_ae_eq_Ioc,← setIntegral_congr_fun measurableSet_Ioo hq]
  unfold tip remainder
  rw [setIntegral_indicator measurableSet_Ioo,inter_self,
    setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift
end
