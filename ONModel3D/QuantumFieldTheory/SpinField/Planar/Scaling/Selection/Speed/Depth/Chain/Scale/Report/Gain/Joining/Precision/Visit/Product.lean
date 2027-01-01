module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Exterior

/-! An exterior reading of an entire product uses no further
equivalence information beyond that of each single input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit

open Network Network.Flow Finset
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested)
open Letter.Period.Magnetic.Recovery.Seed (frameAt slot_nodes act_compose)
open Network.Flow.Slot (Mass Local)
open scoped Classical

variable {κ : Type} {F : Frame κ} {q u v : ℝ} {n k : ℕ}
    (L : Layout F u v n) (H : Layout F q u k)

open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Recovery.Full (socket socket_exterior)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Mark.Tree (nodes)
variable (θ : Wide) (o : F.Tables) (hA : 1 ≤ F.protect) (hu : u < 1/2) (hv : v < 1/2)
    (hi : Invariant F (Flow.value F.cost F.period_pos o θ.width))

include hi in
theorem product {X Y : Fin n → Mass F u} (hr : ∀ i, Same θ o hA hu (X i) (Y i)) :
    Same θ o hA hv (L.product θ hA hu X) (L.product θ hA hu Y) := by
  intro W hw
  let B := test θ o hA hv W
  let P := B.compContinuousMultilinearMap (L.product θ hA hu)
  refine Chart.replace_all P X Y fun z i => ?_
  have ht : Separate (F := F) (u := u) (n := n) (fun x : Fin n → Mass F u =>
      B (L.product θ hA hu x)) :=
    fun x j => product_normal L θ hA hu (Slot.readAt hA hv θ W o (F.slice o θ.width)) x j
  refine mixed θ i (X i) (Y i) ht ht (fun x => ?_) z
  refine (Chart.Child.one_input hA hu L hw hv o hi i x _).trans ?_
  exact (hr i _ (socket_exterior L x i hA hw)).trans
    (Chart.Child.one_input hA hu L hw hv o hi i x _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
