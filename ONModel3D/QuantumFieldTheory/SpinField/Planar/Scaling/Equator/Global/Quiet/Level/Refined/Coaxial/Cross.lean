module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Catch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Transit

/-! All inclusions and the radial delay hold in the chart before rigid transport. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Metric Real Set Biarc
open Bow.Fan (Chart Sweep Wide radialSize)
open Latitude (widths belt)
open Stack.Portal (Tight pitch View Exact)
open scoped RealInnerProductSpace


open Stack.Portal (Rigid)
open Refined.Stack (Local stage probe)

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z : ℂ}

namespace Charts

variable (h : Charts E C β θ a b U u s t ε g X Y Q T V M N)
include h


theorem transit : Transit θ a b U s t (lag E b u) g Q := by
  refine ⟨?_,h.left,h.right,?_⟩
  · intro w hw r hr z
    obtain ⟨hm,hn⟩ := h.toPacket.outside hw hr
    refine ⟨fun hz => covered (h.toPacket.bounded hr.1) (h.stage_low hr.1 hz) hm hn,
      h.across hw hr,?_,fun hh => h.fill hw hr hh.1 hh.2⟩
    intro hz
    obtain ⟨hl,hd⟩ := h.probe_side hw hr hz
    exact ⟨Or.inl hl,hd⟩
  intro w _ x hx hg f hf e he hh r hr v hv hd hz
  rcases hz with hz|hz
  · have hlt : r < v := (lt_add_of_pos_right _
      (lag_pos h.large h.active (h.lower.trans_le h.range.1))).trans_le hd
    exact (h.stage_rule hf hx he hh).grows _ hr.1 _ hv.1 hlt hg hz
  have ht := h.caught hf hx hr.1 hv.1 hd hz (c := b) (Or.inr (Or.inl rfl))
    (abs_of_pos h.active)
  have hs := h.caught hf hx hr.1 hv.1 hd hz (c := -b) (Or.inr (Or.inr rfl))
    (by rw [abs_neg,abs_of_pos h.active])
  exact .inl ⟨hs,.inl ht⟩

end Charts

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
