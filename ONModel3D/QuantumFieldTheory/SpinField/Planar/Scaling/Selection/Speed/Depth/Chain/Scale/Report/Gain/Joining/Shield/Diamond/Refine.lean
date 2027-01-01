module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Diamond.Carry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Refined

/-! The preliminary refinement counts only touched points. The added component contributes neither a count nor a changed item. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond

open Network Network.Flow Network.Flow.Room Finset
open QFTInfra.Foundation (radius)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start
open scoped Classical

variable {κ : Type} {F : Frame κ} {X : Finset Site} {u r A B : ℝ}
    {q s t : Flow.Sphere} {i j x : Item} {k l m n : ℕ}
    {w v : Flow.Family}
variable {g h : Gate F q}
variable {T : Tuning κ} {K : ℝ}
open Transfer (Values openValue)
variable {W V : Values} {d : Transfer.Vector F} {D : Transfer.Dual F}
variable {U : Finset Site} {z : Flow.Family} {P : Values} {c : ℝ}

theorem touched (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) (q : Flow.Sphere) :
    F.touched (tag (w,q)) = ((nodes w).filter fun i => (q,i) ∈ Touches F.protect).card := by
  rw [Frame.touched,touching,sift_card,card_filter,nodes,
    sum_image (Network.Flow.Mark.Tree.injective hf.one F.ratio_ge hw).injOn]
  rfl

theorem yielded (F : Frame κ) (q : Flow.Sphere) (w : Flow.Family) (m : ℕ) :
    nodes (F.yielded m (tag (w,q))).1 = (nodes w).image (Flow.yield F.protect (F.finer m) q) := by
  rw [nodes,nodes,image_image]
  rfl

variable (hf : Fit F) (hv : Remote F u r X v)
    (hq : ∃ x ∈ X, Passage.Kept F u r x q)
    (he : nodes z = nodes w ∪ nodes v)
include hf hv hq he

theorem touched_added (hw : Legal F.protect F.ratio.val w.2)
    (hz : Legal F.protect F.ratio.val z.2) :
    F.touched (tag (z,q)) = F.touched (tag (w,q)) := by
  rw [touched hf hw,touched hf hz,he,filter_union,
    filter_false_of_mem (fun i hi => hv.touches hf hq hi),union_empty]

theorem yielded_added (m : ℕ) :
    nodes (F.yielded m (tag (z,q))).1 = nodes (F.yielded m (tag (w,q))).1 ∪ nodes v := by
  rw [yielded,yielded,he,image_union]
  refine congrArg (((nodes w).image (Flow.yield F.protect (F.finer m) q)) ∪ ·) ?_
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rwa [Flow.yield,ite_eq_right (hv.touches hf hq hj)]
  intro hi
  exact mem_image.mpr ⟨i,hi,by rw [Flow.yield,ite_eq_right (hv.touches hf hq hi)]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Diamond
end
