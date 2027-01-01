module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Avoid

/-! After removing a slot all remaining entries are exterior in that slot's frame, including readings inside the unused region of the enclosing chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery (Exterior Outside)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed Valid)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes)
open Mark.Tree (nodes nodes_join mem_nodes)
open Network.Flow.Slot (Mass Local)
open Precision
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    {L : Layout F u v n} {H : Layout F q u k}
    {D : Set Item} {W : Flow.Family}

open Letter.Period.Magnetic.Initial.Place (act omitAt)
open Letter.Period.Magnetic.Recovery.Full (frame others mem_others)
open Letter.Period.Magnetic.Recovery (apart_move)
open Mark (undo)
variable {θ : Wide} {o : F.Tables} {hA : 1 ≤ F.protect} {hu : u < 1/2} {hv : v < 1/2}

theorem Far.exterior (h : Far L W) (x : Fin n → Slot.Local F u) (i : Fin n) :
    Exterior F u (socket L x i W) := by
  have ht : Valid F (others L x i W) := h.join (omitAt x i)
  obtain ⟨m,hm⟩ := L.period i
  have he : (undo (frame L i)).2.val = F.period^(-m) := by rw [zpow_neg,← hm]; rfl
  refine ⟨⟨Letter.Period.Magnetic.Placement.legal_place _ _ ht.1,Letter.Period.Magnetic.Placement.tuned_place _ _ he ht.2⟩,fun j => ?_⟩
  let a := (others L x i W).2 j
  change Outside F u (act (undo (frame L i)) a)
  rcases (mem_others L x i W a).mp (mem_nodes.mpr ⟨j,rfl⟩) with ha|⟨l,hl,ha⟩
  · exact apart_move (h.2 a ha i)
  exact apart_move (Letter.Period.Magnetic.Recovery.Full.apart L x i ha (L.apart i l hl.symm)).le

theorem Far.single (h : Far L W)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (j : Fin n) (x : Fin n → Slot.Local F u) (M : Mass F u) :
    Visit.test θ o hA hv W (L.product θ hA hu (Function.update (Slot.point θ ∘ x) j M)) =
      Visit.test θ o hA hu (socket L x j W) M := by
  have hl := Letter.Period.Magnetic.Initial.product_tested L θ hA hu (Slot.point θ ∘ x) j
    (Slot.readAt hA hv θ W o (F.slice o θ.width))
  have hr := Visit.tested θ o hA hu (socket L x j W)
  refine congrFun (hl.ext_point θ hr ?_) M
  intro w
  have he : Function.update (Slot.point θ ∘ x) j (Slot.point θ w) =
      fun i => Slot.point θ (Function.update x j w i) := by
    funext i
    by_cases hi : i = j <;> simp [hi]
  change Slot.pairing hA hv θ W o (F.slice o θ.width) (L.product θ hA hu _) = _
  rw [he,L.product_point,Visit.test,Slot.pairing_point,Slot.pairing_point,F.put_slice]
  exact (hi _ _ _ ((h.exterior x j).join hA w)
    (h.join _) (socket_nodes L x j W w)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
