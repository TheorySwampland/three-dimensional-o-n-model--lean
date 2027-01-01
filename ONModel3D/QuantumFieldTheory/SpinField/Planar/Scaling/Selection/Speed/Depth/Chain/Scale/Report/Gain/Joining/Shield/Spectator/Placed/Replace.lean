module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Socket

/-! The same exterior word tests an entire product after replacing every column by an equivalent one. Flattening a nested array also preserves the reading. -/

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

theorem Far.replace (h : Far L W)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    {X Y : Fin n → Mass F u} (hr : ∀ i, Visit.Same θ o hA hu (X i) (Y i)) :
    Visit.test θ o hA hv W (L.product θ hA hu X) =
      Visit.test θ o hA hv W (L.product θ hA hu Y) := by
  let B := Visit.test θ o hA hv W
  let P := B.compContinuousMultilinearMap (L.product θ hA hu)
  refine Chart.replace_all P X Y fun z i => ?_
  have ht : Separate (F := F) (u := u) (n := n) (fun x : Fin n → Mass F u =>
      B (L.product θ hA hu x)) :=
    fun x j => product_normal L θ hA hu (Slot.readAt hA hv θ W o (F.slice o θ.width)) x j
  refine mixed θ i (X i) (Y i) ht ht (fun x => ?_) z
  refine (h.single hi i x _).trans ?_
  exact (hr i _ (h.exterior x i)).trans (h.single hi i x _).symm

theorem Far.flatten (h : Far L W) (H : Layout F q u k)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))
    (hq : q < 1/2) (x : Fin (n*k) → Mass F q) :
    Visit.test θ o hA hv W
      (L.product θ hA hu (fun i => H.product θ hA hq (fun j => x (finProdFinEquiv (i,j))))) =
    Visit.test θ o hA hv W ((Visit.together L H).product θ hA hq x) := by
  let t := Slot.readAt hA hv θ W o (F.slice o θ.width)
  have ha := Letter.Period.Magnetic.Recovery.Seed.Normal.chain (m := fun _ => k)
    (Visit.joinIndex n k) (product_normal L θ hA hu) (fun _ => product_normal H θ hA hq)
  refine separate_eq θ (ha t) (product_normal (Visit.together L H) θ hA hq t) ?_ x
  intro w
  change Visit.test θ o hA hv W
    (L.product θ hA hu (fun i => H.product θ hA hq
      (fun j => Slot.point θ (w (finProdFinEquiv (i,j)))))) =
    Visit.test θ o hA hv W ((Visit.together L H).product θ hA hq (fun i => Slot.point θ (w i)))
  simp only [Letter.Period.Magnetic.Placement.Layout.product_point,Visit.test,Slot.pairing_point,F.put_slice]
  have hd : Avoid L {a | a ∈ nodes W} := h.2
  have ht := (hd.together H).far h.1 (fun i => mem_nodes.mpr ⟨i,rfl⟩)
  refine hi Frame.unit _ _ (h.join _) (ht.join _) ?_
  rw [Chart.Child.act_unit,image_id,nodes_join,nodes_join,Visit.flatten_nodes]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
