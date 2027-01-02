module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occurrence.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Carrier

/-! A specified marked sphere keeps exactly its old inner part when a separated exterior is attached. This statement includes concentric fragments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening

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
open Transfer.Shell (Root)
open Occurrence (number position index)
open Room (Cut cut_at)
variable {a : Wide} {p p' : Root} {s : Flow.Sphere} {b : Transfer.Pair F}


structure Common (F : Frame κ) (u r : ℝ) (X U : Finset Site) (v : Flow.Family)
    (p p' : Root) : Prop extends Side F u r X U v where
  fit : Fit F
  small : Carrier F u r X p.2.2
  full : Carrier F u r U p'.2.2
  old : IsMark p.2.2 p.2.1
  new : IsMark p'.2.2 p'.2.1
  shared : Seam.sphere F p' = Seam.sphere F p
  union : nodes p'.2.2 = nodes p.2.2 ∪ nodes v

theorem common (h : Side F u r X U v) (hf : Fit F)
    (hw : Carrier F u r X w) (hz : Carrier F u r U z) (he : nodes z = nodes w ∪ nodes v)
    (a : Wide) (hi : i ∈ nodes w) (hk : k < i.marks) :
    Common F u r X U v (a,number w i k,w) (a,number z i k,z) := by
  have hi' : i ∈ nodes z := he.symm ▸ mem_union_left _ hi
  refine ⟨h,hf,hw,hz,Occurrence.mark hi hk,Occurrence.mark hi' hk,?_,he⟩
  simp only [Seam.sphere,markSphere,Occurrence.slot_number hi,Occurrence.slot_number hi',
    Occurrence.level]

theorem each_nodes {Y : Type} (f : Y → Item → Item) (q : Y) (v : Flow.Family) :
    nodes (each f q v) = (nodes v).image (f q) := by
  rw [nodes,nodes,image_image]
  rfl

namespace Common

variable (H : Common F u r X U v p p')
include H

theorem beyond (hj : j ∈ nodes v) :
    Room.Outside F.protect F.ratio.val (Seam.sphere F p) j := by
  obtain ⟨i,hi⟩ := Room.slot_index H.old
  have hi' : slot p.2.2 p.2.1 ∈ nodes p.2.2 := mem_nodes.mpr ⟨i,hi.symm⟩
  have ha := H.remote.apart H.small hi' hj
  obtain ⟨hc,_,hl,_⟩ := (Room.mark_at F.ratio H.old).bounds (Room.of_fit H.fit)
  rw [Apart,hc,radius_flip] at ha
  exact Or.inl ((add_le_add (mul_le_mul_of_nonneg_left hl H.fit.pos.le) le_rfl).trans_lt ha)

theorem inner :
    nodes (innerPart F.ratio.val (Seam.sphere F p') p'.2.2) =
      nodes (innerPart F.ratio.val (Seam.sphere F p) p.2.2) := by
  rw [H.shared,innerPart,innerPart,each_nodes,each_nodes,sift_nodes,sift_nodes,H.union,
    filter_union,filter_false_of_mem (s := nodes v)
      (fun _ hj => ((H.beyond hj).mem (Room.of_fit H.fit)).1),union_empty]

theorem outer :
    nodes (outerPart F.ratio.val F.ratio.property (Seam.sphere F p') p'.2.2) =
      nodes (outerPart F.ratio.val F.ratio.property (Seam.sphere F p) p.2.2) ∪ nodes v := by
  have hh (i : Item) (hi : i ∈ nodes v) := H.beyond hi
  have he : (nodes v).image (highItem F.ratio.val F.ratio.property (Seam.sphere F p)) =
      nodes v := by
    have hq : (nodes v).image (highItem F.ratio.val F.ratio.property (Seam.sphere F p)) =
        (nodes v).image id := image_congr (fun x hx => (hh x hx).high (Room.of_fit H.fit))
    rw [hq,image_id]
  rw [H.shared,outerPart,outerPart,each_nodes,each_nodes,sift_nodes,sift_nodes,H.union,
    filter_union,filter_true_of_mem (s := nodes v)
      (fun i hj => ((hh i hj).mem (Room.of_fit H.fit)).2),image_union,he]

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Opening
end
