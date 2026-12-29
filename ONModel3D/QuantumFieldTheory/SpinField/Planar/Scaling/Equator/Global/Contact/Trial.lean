module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Ends
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Buffer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The contact estimate and the central slit bound give common trial
widths for every pair of arms. Only the central slit requires a lower
bound on the lattice radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

variable {S : Finset Sweep.Site → ℝ} {M α δ K ε : ℝ}

theorem Ends.choose (hδ : 0 < δ) (hα : 0 < α) (hε : 0 < ε) (K : ℝ) :
    ∃ d ∈ Ioc (0:ℝ) (min δ (1/2)), K*d^α ≤ ε := by
  have hl : Tendsto (fun d : ℝ => K*d^α) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((Real.continuousAt_rpow_const 0 α (.inr hα.le)).tendsto.const_mul K)
    rw [Real.zero_rpow hα.ne',mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hd : Ioc (0:ℝ) (min δ (1/2)) ∈ 𝓝[>] 0 :=
    Ioc_mem_nhdsGT (lt_min hδ (by norm_num))
  have hd' : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc (0:ℝ) (min δ (1/2)) := hd
  obtain ⟨d,hd',h⟩ := (hd'.and (hl.eventually (gt_mem_nhds hε))).exists
  exact ⟨d,hd',h.le⟩

theorem Ends.trial (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Ends S α δ K) (hδ : 0 < δ) (hα : 0 < α)
    (hm : Arm.Buffer.Slit S) (hε : 0 < ε) :
    ∃ l e : ℝ, 0 < e ∧ e < l ∧ l ≤ 1/2 ∧ ∀ᶠ r in atTop,
      ∀ v ≥ 0, ∀ w ≥ 0, |contact S r (v*r) (w*r) - Arm.Slot.trial S r v w l e| ≤ ε := by
  obtain ⟨l,⟨hl,hu⟩,hb⟩ := Ends.choose hδ hα (half_pos hε) K
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  obtain ⟨e,he',he'',hc⟩ := hm l hl h₂ (ε/2) (half_pos hε)
  refine ⟨l,e,he',he'',h₂,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),hc] with r hr hc' v hv w hw
  have ha := abs_sub_le (contact S r (v*r) (w*r)) (clipped S r v w l)
    (Arm.Slot.trial S r v w l e)
  have hd := h.vertical hr hv hw hl h₁
  rw [abs_of_nonneg hd.1] at ha
  have hu' := (clipped_error hs r v w l e).trans (Arm.Buffer.middle_le hs he ..)
  linarith only [ha,hd.2.trans hb,hu'.trans hc']

theorem Ends.fine (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Ends S α δ K) (hδ : 0 < δ) (hα : 0 < α)
    (hm : Arm.Buffer.Slit S) : Arm.Fine S := by
  intro v w hv hw ε hε
  obtain ⟨l,e,he',hl,_,ha⟩ := h.trial hs he hδ hα hm hε
  exact ⟨l,e,he',hl,ha.mono fun _ hr => hr v hv.le w hw.le⟩

theorem Ends.coarse (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Ends S α δ K) (hδ : 0 < δ) (hα : 0 < α)
    (hm : Arm.Buffer.Slit S) : Arm.Coarse S := by
  obtain ⟨l,e,he',hl,hu,hb⟩ := h.trial hs he hδ hα hm zero_lt_one
  refine ⟨l,e,1,he',by linarith only [hl,hu],hl.le,?_⟩
  filter_upwards [hb] with r hr p _ w hw
  linarith only [(abs_le.mp (hr (p^2) (sq_nonneg p) w (zero_le_one.trans hw))).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
