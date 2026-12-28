module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Front.Boundary

/-! # The four finite entropy sections

Dropping the null levels identifies both the initial and the
final regions for each advance. The transformed windows agree
with the two-sided exhaustion in the front coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

theorem lower_before (h : Test F) (hu : 8*F.R ≤ u) (hz : Safe F z) :
    z ∈ F.lower ∪ Depth.extra F u ↔
      put F z ∈ lane F.R (graph F) (-F.e) ∩ Flux.slab (2*F.R) (u+1) u := by
  have hb := abs_le.mp (Depth.graph_bound h (F.x z))
  have he := h.positive
  have ht := h.thin
  obtain ⟨h₀,h₁,h₂⟩ := hz
  simp only [Frame.lower,Frame.band,Frame.zone,Depth.extra,Depth.core,Depth.span,
    Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff,mem_ofPred_eq,lane,translate,Flux.slab,
    mem_strip,put_abs,put_graph]
  have hq : (put F z).re = -F.y z := rfl
  simp only [hq,abs_lt]
  grind


theorem lower_after (h : Test F) (hu : 8*F.R ≤ u) (hz : Safe F z) :
    z ∈ F.band ∪ (F.lower ∪ Depth.extra F u) ↔
      put F z ∈ lane F.R (graph F) F.e ∩ Flux.slab (2*F.R) (u+1) u := by
  have hb := abs_le.mp (Depth.graph_bound h (F.x z))
  have he := h.positive
  have ht := h.thin
  obtain ⟨h₀,h₁,h₂⟩ := hz
  simp only [Frame.lower,Frame.band,Frame.zone,Depth.extra,Depth.core,Depth.span,
    Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff,mem_ofPred_eq,lane,translate,Flux.slab,
    mem_strip,put_abs,put_graph]
  have hq : (put F z).re = -F.y z := rfl
  simp only [hq,abs_lt]
  grind


theorem upper_before (h : Test F) (hu : 8*F.R ≤ u) (hz : Safe F z) :
    z ∈ F.upper ∪ Depth.extra (Depth.reverse F) u ↔
      -put F z ∈ lane F.R (turn (graph F)) (-F.e) ∩ Flux.slab (2*F.R) (u+1) u := by
  have hb := abs_le.mp (Depth.graph_bound h (F.x z))
  have he := h.positive
  have ht := h.thin
  obtain ⟨h₀,h₁,h₂⟩ := hz
  simp only [Frame.upper,Frame.band,Frame.zone,Depth.extra,Depth.core,Depth.span,
    Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff,mem_ofPred_eq,lane,translate,Flux.slab,
    mem_strip,Complex.neg_re,Complex.neg_im,turn,neg_neg,abs_neg,put_abs,put_graph]
  simp only [Depth.reverse_y,show (Depth.reverse F).R = F.R from rfl,
    show (Depth.reverse F).e = F.e from rfl,show (Depth.reverse F).x z = F.x z from rfl]
  have hq : (put F z).re = -F.y z := rfl
  simp only [hq,abs_lt]
  grind


theorem upper_after (h : Test F) (hu : 8*F.R ≤ u) (hz : Safe F z) :
    z ∈ F.band ∪ (F.upper ∪ Depth.extra (Depth.reverse F) u) ↔
      -put F z ∈ lane F.R (turn (graph F)) F.e ∩ Flux.slab (2*F.R) (u+1) u := by
  have hb := abs_le.mp (Depth.graph_bound h (F.x z))
  have he := h.positive
  have ht := h.thin
  obtain ⟨h₀,h₁,h₂⟩ := hz
  simp only [Frame.upper,Frame.band,Frame.zone,Depth.extra,Depth.core,Depth.span,
    Set.mem_inter_iff,Set.mem_union,Set.mem_sdiff,mem_ofPred_eq,lane,translate,Flux.slab,
    mem_strip,Complex.neg_re,Complex.neg_im,turn,neg_neg,abs_neg,put_abs,put_graph]
  simp only [Depth.reverse_y,show (Depth.reverse F).R = F.R from rfl,
    show (Depth.reverse F).e = F.e from rfl,show (Depth.reverse F).x z = F.x z from rfl]
  have hq : (put F z).re = -F.y z := rfl
  simp only [hq,abs_lt]
  grind

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Front
end
