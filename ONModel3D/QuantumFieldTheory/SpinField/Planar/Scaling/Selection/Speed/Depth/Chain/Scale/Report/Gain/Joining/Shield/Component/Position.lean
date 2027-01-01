module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Tree.Shape

/-! Index each point correction by its actual item, independently of the ambient enumeration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Network.Flow.Room (slot_eq)
open scoped Classical

variable {κ I Z J Q : Type} {F : Frame κ} {T : Tuning κ}
    {u r B C K : ℝ} {X Y V : Finset Site} {a η θ : Wide}
    {w v : Flow.Family} {m l n : ℕ}

def points (w : Flow.Family) := (nodes w).filter fun x => x.marks = 0

theorem points_join (w v : Flow.Family) :
    points (Flow.join w v) = points w ∪ points v := by
  rw [points,nodes_join,filter_union]
  rfl

theorem point_sum (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (f : Item → ℝ) :
    (∑ i ∈ range w.1, if IsPoint w i then f (Contact.leg w i) else 0) =
      ∑ x ∈ points w, f x := by
  rw [points,sum_filter,nodes,sum_image
    (Network.Flow.Mark.Tree.injective hf.one F.ratio_ge hw).injOn,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [IsPoint,Contact.leg,slot_eq,i.isLt,true_and]

theorem sift_nodes {A : Type} (S : Set (A × Item)) (x : A) (w : Flow.Family) :
    nodes (sift S x w) = (nodes w).filter (fun y => (x,y) ∈ S) := by
  ext y
  rw [mem_filter,mem_nodes,mem_nodes]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨⟨Room.back S x w i,rfl⟩,Room.back_mem S x w i⟩
  rintro ⟨⟨i,rfl⟩,hi⟩
  obtain ⟨j,hj⟩ := Room.back_surj hi
  exact ⟨j,(Room.sift_back S x w j).trans (congrArg w.2 hj)⟩

def edit (F : Frame κ) (T : Tuning κ) (b : Contact.End F) (n : ℕ)
    (w : Flow.Family) (x : Item) :=
  Contact.output F T b n (Flow.root w x)

theorem edit_nodes (h : Room.Margins F T) (b : Contact.End F) (n : ℕ)
    (w : Flow.Family) (x : Item) :
    nodes (edit F T b n w x) =
      (nodes w).filter (fun y => (x,y) ∈ Differs) ∪
        nodes (Contact.segment F T b (Room.socket x) n) := by
  rw [edit,Contact.output_eq h,nodes_join,Flow.root,sift_nodes]
  rfl

theorem edit_same (h : Room.Margins F T) (b : Contact.End F) (n : ℕ)
    (he : nodes w = nodes v) (x : Item) :
    nodes (edit F T b n w x) = nodes (edit F T b n v x) := by
  rw [edit_nodes h,edit_nodes h,he]

theorem leg_of_point {x : Item} (hx : x ∈ points w) :
    ∃ m, IsPoint w m ∧ Contact.leg w m = x := by
  obtain ⟨hx,hh⟩ := mem_filter.mp hx
  obtain ⟨i,rfl⟩ := mem_nodes.mp hx
  exact ⟨i.val,⟨i.isLt,(congrArg Item.marks (slot_eq w i 0)).trans hh⟩,slot_eq w i 0⟩

theorem edit_supported (p : Contact.Setup F T u) (b : Contact.End F) (n : ℕ)
    (hw : Carrier F u r X w) {x : Item} (hx : x ∈ points w) :
    Carrier F u r X (edit F T b n w x) := by
  obtain ⟨m,hm,rfl⟩ := leg_of_point hx
  obtain ⟨_,he,hc⟩ := p.support b n ⟨w,hw⟩ hm hw
  rw [he] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
