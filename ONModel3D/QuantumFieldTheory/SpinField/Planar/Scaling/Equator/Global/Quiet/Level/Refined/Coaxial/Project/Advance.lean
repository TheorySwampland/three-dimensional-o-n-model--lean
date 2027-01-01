module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Rung

/-! For a point on the positive side outside the common base, use
its continuous preimage and a single angular cut throughout the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Stack.Portal (Rigid place)
open Refined.Stack (Local stage probe)
open scoped Pointwise RealInnerProductSpace

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z y : ℂ}
    {A B : Set ℂ}

variable {d : ℝ}

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hd : Transit θ a b U s t d g Q)
include h hd

theorem advance {r' : ℝ} (hw : w ∈ widths) (hr : r ∈ Local w)
    (hr' : r' ∈ Local w) (he : r+d ≤ r') :
    Stack.ceiling a w (draw θ Q w r (stage g r b U s)) (draw θ Q w r (probe g r b U)) ⊆
      Stack.stock a w (draw θ Q w r' (stage g r' b U s)) := by
  intro y hy
  by_cases hb : y ∈ Pencil.base a w
  · exact .inr hb
  have hu : y ∈ Pencil.top a w ∧
      y ∈ draw θ Q w r (stage g r b U s) ∪ draw θ Q w r (probe g r b U) := by
    rcases hy with hy|hy
    · exact ⟨hy.2,.inl (Or.resolve_right hy.1 hb)⟩
    obtain ⟨z,hz,hi⟩ := draw_mem.mp hy
    have h' := ((hd.localize w hw r hr z).2.2.1 hz).1
    rw [hi] at h'
    exact ⟨h',.inr hy⟩
  obtain ⟨f,hf,hg⟩ := h.path hw (top_wide a w hu.1)
  obtain ⟨e,hc,hh⟩ := Stack.Guide.gate h.move hf
    (show s ∈ Icc 0 π from ⟨h.first,h.mono.trans h.last⟩)
  have hp := gap_positive (show Pencil.Small a from
    ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩) hw hu.1 hb
  have hx : ‖Stack.Guide.turn w (stereo y)‖ = 1 := by rw [(Stack.Guide.turn w).norm_map,stereo_unit]
  refine .inl ((h.draw_iff hr'.1 (hg r' hr'.1)).mpr
    (hd.advance w hw _ hx hp f hg e hc hh r hr r' hr' he ?_))
  exact Or.imp (h.draw_iff hr.1 (hg r hr.1)).mp (h.draw_iff hr.1 (hg r hr.1)).mp hu.2

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
