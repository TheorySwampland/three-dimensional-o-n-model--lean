module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Cell

/-! Choosing a point as root erases no item in the other component. The shell and both contact replacements therefore inherit the same exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence

open Network Network.Flow Finset MeasureTheory
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (slot_eq markSet mem_markSet pair_mark)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open Acceleration.Start.Transfer (Values)
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {T : Tuning κ} {u r K : ℝ}
    {X U : Finset Site} {w z v : Flow.Family} {n k m l : ℕ} {i j : Item}

variable (h : Side F u r X U v) (hf : Fit F) (hw : Carrier F u r X w)
    (he : nodes z = nodes w ∪ nodes v)
include h hf hw he

theorem select (hi : i ∈ nodes w) :
    (nodes z).filter (fun j => (i,j) ∈ Differs) =
      (nodes w).filter (fun j => (i,j) ∈ Differs) ∪ nodes v := by
  rw [he,filter_union,filter_true_of_mem (s := nodes v) (fun _ hj => h.remote.differs hf hw hi hj)]

theorem edit_added (hm : Room.Margins F T) (hi : i ∈ nodes w) (b : Contact.End F)
    (n : ℕ) :
    nodes (edit F T b n z i) = nodes (edit F T b n w i) ∪ nodes v := by
  rw [edit_nodes hm,edit_nodes hm,select h hf hw he hi,union_right_comm]

theorem husk_added (T : Tuning κ) (hi : i ∈ nodes w) (n : ℕ) :
    nodes (F.husk T (Flow.root z i,n)) = nodes (F.husk T (Flow.root w i,n)) ∪ nodes v := by
  simp only [Frame.husk,Flow.root,nodes_join,sift_nodes,select h hf hw he hi]
  rw [union_right_comm]

theorem word_added (T : Tuning κ) (hm : IsPoint w m) (hl : Contact.leg z l = Contact.leg w m)
    (n : ℕ) :
    nodes (F.husk T (Contact.entry l z,n)) = nodes (F.husk T (Contact.entry m w,n)) ∪ nodes v := by
  have hi : Contact.leg w m ∈ nodes w :=
    mem_nodes.mpr ⟨⟨m,hm.1⟩,(slot_eq w ⟨m,hm.1⟩ 0).symm⟩
  rw [Contact.entry,Contact.entry,hl,husk_added h hf hw he T hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Occurrence
end
