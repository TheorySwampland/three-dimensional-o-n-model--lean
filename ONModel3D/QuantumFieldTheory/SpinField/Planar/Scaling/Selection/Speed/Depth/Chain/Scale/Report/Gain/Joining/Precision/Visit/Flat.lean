module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Product

/-! Extend agreement on the flattened point diagrams to
arbitrary masses in the fine cells by separate normality. -/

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

variable (hq : q < 1/2)

include hi in
theorem flatten (x : Fin (n*k) → Mass F q) :
    Same θ o hA hv
      (L.product θ hA hu (fun i => H.product θ hA hq (fun j => x (finProdFinEquiv (i,j)))))
      ((together L H).product θ hA hq x) := by
  intro W hw
  let t := Slot.readAt hA hv θ W o (F.slice o θ.width)
  have ha := Letter.Period.Magnetic.Recovery.Seed.Normal.chain (m := fun _ => k)
    (joinIndex n k) (product_normal L θ hA hu) (fun _ => product_normal H θ hA hq)
  refine separate_eq θ (ha t) (product_normal (together L H) θ hA hq t) ?_ x
  intro w
  change test θ o hA hv W
    (L.product θ hA hu (fun i => H.product θ hA hq
      (fun j => Slot.point θ (w (finProdFinEquiv (i,j)))))) =
    test θ o hA hv W ((together L H).product θ hA hq (fun i => Slot.point θ (w i)))
  simp only [Letter.Period.Magnetic.Placement.Layout.product_point]
  exact congruent θ o hA hv hi _ _ (flatten_nodes L H w) W hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
