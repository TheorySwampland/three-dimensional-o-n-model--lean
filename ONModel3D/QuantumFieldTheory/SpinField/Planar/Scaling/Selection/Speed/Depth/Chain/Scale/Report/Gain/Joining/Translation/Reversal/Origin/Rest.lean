module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Single

/-! The background portion of the initial seed uses precisely its own letter slots. The microscopic push followed by translation gives the diagram of the ordinary layer. -/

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

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered Sample)
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Layout)
open Slot (scale)
open Precision.Circuit.Exterior (act_one)

variable {H δ : ℝ} {m n ℓ : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Parent.Length F u (scale F ℓ).val δ)
    (hs : (scale F ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "v₀" => Subtype.val (scale F ℓ) * (1/2+δ)
set_option maxHeartbeats 1100000

def restGraph (η : Wide) (Y : Finset Site) (x : Input F u (v₀) (r₀) B) :
    Space F ((r₀)/2) (r₀) Y :=
  (Start.layout F (scale F ℓ).property le_rfl (rest Y)).product η g.protect hs
    (fun i => Shrink.push ℓ g.small g.protect η (x (.letter (rest Y i).val)))

theorem rest_uses (η : Wide) (Y : Finset Site) :
    Uses (Y.image Port.letter) (restGraph g hs η Y (B := B)) := by
  let e (i : Fin Y.card) := Port.letter (rest Y i).val
  have hi : Function.Injective e := fun _ _ h =>
    (rest Y).injective (Subtype.ext (Port.letter.inj h))
  have he : univ.image e = Y.image Port.letter := by
    ext j
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨_,(rest Y i).property,rfl⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi⟩ := (rest Y).surjective ⟨y,hy⟩
    exact ⟨i,mem_univ _,congrArg Port.letter (congrArg Subtype.val hi)⟩
  rw [← he]
  refine Action.singleton (P := Atom F u (v₀) (r₀) B) e hi
    (E := fun _ => Fiber F ((r₀)/2) (r₀) {0})
    (p := fun i z => Shrink.push ℓ g.small g.protect η (z (e i))) ?_
    ((Start.layout F (scale F ℓ).property le_rfl (rest Y)).product η g.protect hs)
    (fun _ => Turn.tested_slot _ _ _ _)
  exact fun i => (Uses.slot (P := Atom F u (v₀) (r₀) B) (e i)).move
    (Shrink.push ℓ g.small g.protect η) (fun _ => tested_shrink ℓ g.small g.protect η)

theorem render_rest (η : Wide) (Y : Finset Site) :
    Rendered g η id (Y.image Port.letter) (restGraph g hs η Y (B := B)) := by
  refine ⟨rest_uses g hs η Y,fun x => ?_⟩
  let z (i) := (rest Y i).val
  let a (i) : Slot.Local F u := x (.letter (z i))
  let L := Start.layout F (scale F ℓ).property le_rfl (rest Y)
  refine ⟨L.assemble (fun i => Shrink.graph ℓ g.small (a i)),?_,?_⟩
  · change L.product η g.protect hs
      (fun i => Shrink.push ℓ g.small g.protect η (Slot.point η (a i))) = _
    simp only [Shrink.push_point,Layout.product_point]
  rw [Action.trace,image_id]
  ext w
  rw [Turn.assembled,mem_biUnion]
  have he (i) :
      w ∈ (nodes (Shrink.graph ℓ g.small (a i)).val).image (act (L.center i,L.scale i)) ↔
      w ∈ Action.graph g x (.letter (z i)) := by
    change w ∈ (nodes (Placement.place 0 (scale F ℓ) (a i).val)).image
      (act ((r₀) • embed (z i),⟨1,one_pos⟩)) ↔
      w ∈ nodes (Placement.place ((r₀) • embed (z i)) (scale F ℓ) (a i).val)
    rw [act_one,← Turn.translated,Support.translate_place,zero_add]
  simp only [he]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,mem_image_of_mem _ (rest Y i).property,hi⟩
  rintro ⟨j,hj,hw⟩
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨i,hi⟩ := (rest Y).surjective ⟨y,hy⟩
  exact ⟨i,by rw [show z i = y from congrArg Subtype.val hi]; exact hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
