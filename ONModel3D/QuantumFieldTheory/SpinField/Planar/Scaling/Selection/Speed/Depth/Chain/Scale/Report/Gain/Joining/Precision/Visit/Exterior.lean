module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Replace

/-! Two input masses can be interchanged whenever all
admissible exterior diagrams have the same reading on them. -/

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

def test (W : Flow.Family) := Slot.pairing hA hv θ W o (F.slice o θ.width)

def Same (X Y : Mass F v) :=
  ∀ W : Flow.Family, Exterior F v W → test θ o hA hv W X = test θ o hA hv W Y

def Respects (A : Mass F v →L[ℝ] ℝ) :=
  ∀ X Y, Same θ o hA hv X Y → A X = A Y

include hi in
theorem congruent (X Y : Slot.Local F v) (he : nodes X.val = nodes Y.val) :
    Same θ o hA hv (Slot.point θ X) (Slot.point θ Y) := by
  intro W hw
  rw [test,Slot.pairing_point,Slot.pairing_point,F.put_slice]
  refine hi Frame.unit _ _ (hw.join hA _) (hw.join hA _) ?_
  rw [Chart.Child.act_unit,image_id,Mark.Tree.nodes_join,Mark.Tree.nodes_join,he]

theorem tested (W : Flow.Family) : Tested (test θ o hA hv W) := ⟨_,fun _ => rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit
end
