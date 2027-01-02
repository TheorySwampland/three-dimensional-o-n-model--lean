module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Arrangement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Match

/-! Read an ordered half-cell product in any enumeration. The singleton case also covers the special placement used by the linear source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit.Action (Uses)
open Precision.Circuit
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {a : Space F u r X} {b : Space F v r Y}
    {p q : Site → Space F (r/2) r {0}}
set_option maxHeartbeats 950000

theorem Arranged.layout (η : Wide) (p : Site → Space F (r/2) r {0})
    (e : Fin k ≃ ↥X) (hr : 0 < r) (hu : r/2 ≤ u) (hf : 1 ≤ F.protect)
    (hs : r/2 < 1/2) :
    Arranged η p ((Start.layout F hr hu e).product η hf hs (fun i => p (e i).val)) := by
  let L := Start.layout F hr hu e
  let j := fun i => (e i).val
  refine ⟨fun a => L.product η hf hs (fun i => a (j i)),?_,rfl,fun x => ?_⟩
  · have hi : Function.Injective j := Subtype.val_injective.comp e.injective
    have he : univ.image j = X := by
      ext i
      rw [mem_image]
      constructor
      · rintro ⟨k,_,rfl⟩
        exact (e k).property
      intro h
      obtain ⟨k,hk⟩ := e.surjective ⟨i,h⟩
      exact ⟨k,mem_univ _,congrArg Subtype.val hk⟩
    have h := Action.singleton (P := fun _ : Site => Fiber F (r/2) r {0}) j hi
      (p := fun i a => a (j i)) (fun i => Uses.slot (j i)) (L.product η hf hs)
      (fun _ => Turn.tested_slot _ _ _ _)
    rw [he] at h
    exact h
  refine ⟨L.assemble (fun i => x (j i)),Support.Layout.product_point ..,?_⟩
  ext w
  rw [Turn.assembled,mem_biUnion]
  have he (i : Fin k) : w ∈ (nodes (x (j i)).val).image (act (L.center i,L.scale i)) ↔
      w ∈ pieces r x (j i) := by
    change w ∈ (nodes (x (j i)).val).image (act (r • embed (j i),⟨1,one_pos⟩)) ↔
      w ∈ nodes (Placement.translate (r • embed (j i)) (x (j i)).val)
    rw [Precision.Circuit.Exterior.act_one,Turn.translated]
  simp only [he]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨j i,(e i).property,hi⟩
  rintro ⟨s,hs,hw⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨s,hs⟩
  exact ⟨i,by rw [show j i = s from congrArg Subtype.val hi]; exact hw⟩

theorem Arranged.single (η : Wide) (p : Site → Space F (r/2) r {0}) (s : Site) :
    Arranged η p (Start.move F (r/2) r s (p s)) := by
  refine ⟨fun a => Start.move F (r/2) r s (a s),?_,rfl,fun x => ?_⟩
  · exact (Uses.slot (P := fun _ : Site => Fiber F (r/2) r {0}) s).move
      (Start.move F (r/2) r s) fun _ => Turn.tested_reindex _ _
  exact ⟨Start.relocate s (x s),Start.move_point ..,by rw [singleton_biUnion]; rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
