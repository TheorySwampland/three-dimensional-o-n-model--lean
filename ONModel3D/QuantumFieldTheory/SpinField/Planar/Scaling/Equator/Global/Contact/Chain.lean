module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Chain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Apron.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Area
import Mathlib.Tactic.Linarith

/-! # Restore the right wing by a decreasing sequence of cutoffs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open scoped Topology

variable {S : Finset Sweep.Site → ℝ} {M r v w d e : ℝ}

theorem drop_tendsto (hs : StripEntropy S M) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Tendsto (drop S r v w) (𝓝[>] 0) (𝓝 0) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hs.site 0 ∅)
  have ht : Tendsto (fun d : ℝ => 2*(2*d^3*r^2)*M) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ((((hi.pow 3).const_mul 2).mul_const (r^2)).const_mul 2).mul_const M
  refine squeeze_zero' (.of_forall fun d => charge_nonneg hs.submod
    (window_last ..) (window_front ..) ((apart_wings hr hw hv).symm.mono_left sdiff_subset)) ?_ ht
  filter_upwards [self_mem_nhdsWithin,
    (show Iio (1:ℝ) ∈ 𝓝[>] 0 from mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))]
    with d hd hd'
  have hsub : last r v d ⊆ Step.tip .east r d := by
    intro z hz
    obtain ⟨hy,hx,hc,_⟩ := last_geometry hz
    exact Step.mem_tip.mpr ⟨hy,hc,hx⟩
  have ha := (measureReal_mono hsub (Step.window_tip ..).bounded.measure_lt_top.ne).trans
    (Step.tip_area .east hr hd (le_of_lt hd'))
  exact (Step.Apron.charge_area hs.site (window_last ..)
    ((window_D r).union (window_right ..)) (window_front ..)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hM)

theorem drop_sub (S : Finset Sweep.Site → ℝ) (hr : 0 < r) (h : e ≤ d) :
    drop S r v w d - drop S r v w e =
      charge S (band r v d e) (D r ∪ right r v d) (front r w) := by
  have hi : right r v d ⊆ right r v e :=
    fun _ hz => ⟨hz.1,(mul_le_mul_of_nonneg_right h hr.le).trans hz.2⟩
  have hu : band r v d e ∪ last r v e = last r v d := by
    ext z
    have := @hi z
    have hh : right r v e ⊆ back r v := inter_subset_left
    unfold band last
    grind
  have hj : D r ∪ right r v d ∪ band r v d e = D r ∪ right r v e := by
    unfold band
    grind
  have hh := chain_left S (window_band r v d e) (window_last r v e)
    ((window_D r).union (window_right r v d)) (window_front r w)
  rw [hu,hj] at hh
  rw [drop,drop,hh,add_sub_cancel_right]

theorem contact_split (S : Finset Sweep.Site → ℝ) (r v w d : ℝ) :
    contact S r (w*r) (v*r) =
      charge S (right r v d) (D r) (front r w) + drop S r v w d := by
  change charge S (front r w) (D r) (back r v) = _
  rw [charge_symm,← back_eq r v d,chain_left S (window_right ..)
    (window_last ..) (window_D r) (window_front ..)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
