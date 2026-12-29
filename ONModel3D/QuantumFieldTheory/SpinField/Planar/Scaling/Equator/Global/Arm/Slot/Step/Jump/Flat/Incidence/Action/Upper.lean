module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Action.Geometry
import Mathlib.Tactic.Linarith

/-! Sweep the changing upper arm while the lower front stays fixed.
Any discrepancy between a strict history and the contact graph
is invisible after averaging the orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {S : Finset Sweep.Site → ℝ} {b T H m A B p q : ℝ}
    {f : ℝ → ℝ → ℝ} {mark : ℂ → ℝ} {z : ℂ}

namespace Path

private theorem upper_order (h : Path H p q f mark) (hz : z ∈ region H p q f)
    {w : ℂ} (hw : w ∈ region H p q f) (he : w.re ≠ f (mark z) w.im) :
    mark w < mark z ↔ f (mark z) w.im < w.re := by
  obtain ⟨hw',hw''⟩ := h.inverse _ hw
  have hz' := (h.inverse _ hz).1
  constructor
  · intro hh
    exact lt_of_le_of_ne ((h.mono _ hw' _ hz' hh.le _ hw.1).trans_eq hw'') he.symm
  intro hh
  by_contra! hn
  exact hh.not_ge (hw''.symm.trans_le (h.mono _ hz' _ hw' hn _ hw.1))

private theorem upper_read (h : Path H p q f mark) (hz : z ∈ region H p q f)
    (S : Finset Sweep.Site → ℝ) (T m A : ℝ) :
    inside S (history (region H p q f) (J T H m A (f p)) mark z) z =
      inside S (J T H m A (f (mark z))) z := by
  apply integral_congr_ae
  filter_upwards [(h.profile _ (h.inverse _ hz).1).avoid z] with a ha
  apply congrArg (lower S)
  ext i
  let w := z + rotation a (embed i)
  change w ∈ history _ _ _ z ↔ w ∈ J T H m A (f (mark z))
  by_cases hi : i = 0
  · simp [w,hi,history,J,D,U]
    have he := (h.inverse _ hz).2
    have h₁ := hz.1.1
    have h₂ := hz.2.2
    grind
  change (w ∈ J T H m A (f p) ∨ (w ∈ region H p q f ∧ mark w < mark z)) ↔ _
  have hs := (h.inverse _ hz).1
  have hm := h.mono p (left_mem_Icc.mpr h.le) (mark z) hs hs.1 w.im
  have hn := h.mono (mark z) hs q (right_mem_Icc.mpr h.le) hs.2 w.im
  have hw (hu : w ∈ region H p q f) := h.upper_order hz hu (ha i hi hu.1)
  simp only [J,U,region,mem_union,mem_ofPred_eq,mem_Ioo] at *
  grind

theorem integrable_upper (h : Path H p q f mark) (hb : SiteBound S b) (T m A : ℝ) :
    IntegrableOn (fun z => inside S (J T H m A (f (mark z))) z) (region H p q f) := by
  have : IsFiniteMeasure (volume.restrict (region H p q f)) :=
    isFiniteMeasure_restrict.mpr h.window.bounded.measure_lt_top.ne
  have hm := measurable_history h.measurable_region
    (measurable_J T H m A h.first.1) h.measurable
  refine (Integrable.of_bound (measurable_inside S hm measurable_id').aestronglyMeasurable
    b (.of_forall fun z => ?_)).congr ?_
  · rw [Real.norm_eq_abs]
    exact inside_bound hb _ _
  filter_upwards [ae_restrict_mem h.measurable_region] with z hz
  exact h.upper_read hz S T m A

theorem upper (h : Path H p q f mark) (hs : StripEntropy S b) (hT : 0 < T) (hH : 0 < H)
    (m A : ℝ) :
    Tendsto (fun n => average S (J T H m A (f q) ∩ Flux.exhaust (T+H) n) -
      average S (J T H m A (f p) ∩ Flux.exhaust (T+H) n)) atTop
      (𝓝 (∫ z in region H p q f, inside S (J T H m A (f (mark z))) z)) := by
  have hl := Flux.tendsto_sweep (Y := T+H) hs.submod hs.translate hs.site h.window
    (measurable_J T H m A h.first.1) (disjoint ..) h.measurable h.untied
  have hx : J T H m A (f p) ∪ region H p q f ⊆ Flux.window (T+H) := by
    rw [h.union_region]
    intro z hz
    change |z.im| < T + H
    rcases hz with hz | hz
    · exact abs_lt.mpr ⟨by linarith only [hz.1,hH],by linarith only [hz.2.1,hH,hT]⟩
    exact abs_lt.mpr ⟨by linarith only [hz.1,hT,hH],by linarith only [hz.2.1,hT]⟩
  specialize hl hx
  rw [h.union_region] at hl
  have hi : (∫ z in region H p q f, inside S (J T H m A (f (mark z))) z) =
      ∫ z in region H p q f, inside S (history (region H p q f) (J T H m A (f p)) mark z) z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem h.measurable_region] with z hz
    exact (h.upper_read hz S T m A).symm
  rw [hi]
  exact hl

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
