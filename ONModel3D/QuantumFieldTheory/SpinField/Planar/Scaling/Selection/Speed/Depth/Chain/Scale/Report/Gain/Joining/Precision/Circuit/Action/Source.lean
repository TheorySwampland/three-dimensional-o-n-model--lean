module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Render
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Sheet

/-! The diagram at a fine layer has exactly the old nodes, all chosen component nodes and the positioned ordinary letter nodes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open Calibration
open Support (Space Fiber Layout)
open Register (Packet lattice)
open Board (RoomFor)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u v r w s H δ : ℝ} {B U X Y Z : Finset Site}
    {D : Finset (Finset Site)} {m n : ℕ} (g : Cluster.Scheme F u r H δ m n)
    (l : Parent.Length F u r δ) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000
open Mark.Tree (nodes mem_nodes nodes_join)
open Letter.Period.Magnetic
open Stress.Fixed.Construction.Mesh.Root (embed)
open Exterior (Reading Separation)
open Initial.Place (Invariant act)
variable {S R : Finset Port} {f : Item → Item}
    {a : Input F u (r*(1/2+δ)) r B → Space F w r X}
    {b : Input F u (r*(1/2+δ)) r B → Space F s r Y}

open Translation.Packet (packets mem_packets)
open Board (available vacant)

theorem render_old :
    Rendered g η id {Port.old} (fun z : Input F u (v₀) r B => z .old) := by
  refine ⟨Uses.slot (P := Atom F u (v₀) r B) Port.old,fun x => ⟨x .old,rfl,?_⟩⟩
  rw [trace,singleton_biUnion,image_id]
  rfl

theorem render_active (hp : Packet H D) :
    Rendered g η id (D.image Port.group) (active g η hp (B := B)) := by
  refine ⟨active_slots g η hp,fun x => ?_⟩
  let a (i) : Fiber F (v₀) r (Cluster.site hp i) := x (Port.group (Cluster.site hp i))
  refine ⟨(Raise.occupied g hp).assemble a,Layout.product_point ..,?_⟩
  rw [trace,image_id]
  ext z
  rw [Turn.assembled,mem_biUnion]
  have he (i) :
      z ∈ (nodes (a i).val).image
        (act ((Raise.occupied g hp).center i,(Raise.occupied g hp).scale i)) ↔
      z ∈ graph g x (.group (Cluster.site hp i)) := by
    change z ∈ (nodes (a i).val).image (act (0,⟨1,one_pos⟩)) ↔ _
    rw [Exterior.act_identity,image_id]
    rfl
  simp only [he]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,mem_image_of_mem _ (hp.enumerate i).property,hi⟩
  rintro ⟨j,hj,hz⟩
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hj
  obtain ⟨i,hi⟩ := hp.enumerate.surjective ⟨X,hX⟩
  exact ⟨i,by rw [Cluster.site,hi]; exact hz⟩

theorem render_idle (Y : Finset Site) :
    Rendered g η id (Y.image Port.letter) (idle g l η Y (B := B)) := by
  refine ⟨idle_slots g l η Y,fun x => ?_⟩
  let z (i) := (Y.equivFin.symm i).val
  let a (i) : Slot.Local F u := x (.letter (z i))
  let L := Raise.ordinary g l.small l.lattice Y
  refine ⟨L.assemble (fun i => Support.single r (a i)),?_,?_⟩
  · change L.product η g.protect g.small
      (fun i => Support.toSingle r (Slot.point η (a i))) = _
    simp only [Turn.single_point,Layout.product_point]
  rw [trace,image_id]
  ext v
  rw [Turn.assembled,mem_biUnion]
  have he (i) : v ∈ (nodes (Support.single r (a i)).val).image (act (L.center i,L.scale i)) ↔
      v ∈ graph g x (.letter (z i)) := by
    change _ ↔ v ∈ nodes (Placement.place (L.center i) (L.scale i) (a i).val)
    exact iff_of_eq (congrArg (fun w : Finset Item => v ∈ w)
      (Initial.Place.nodes (L.center i,L.scale i) (a i).val).symm)
  simp only [he]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨_,mem_image_of_mem _ (Y.equivFin.symm i).property,hi⟩
  rintro ⟨j,hj,hv⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact ⟨Y.equivFin ⟨x,hx⟩,by simp only [z,Equiv.symm_apply_apply]; exact hv⟩

theorem render_sheet (hB : B ⊆ U) (hd : D ∈ packets H (available H U B)) :
    Rendered g η id (bundle D (vacant U B D)) (sheet g l η hB hd) :=
  ((render_old g η).glue (render_active g η (mem_packets.mp hd).2) disjoint_old
    (Board.active_room g (Board.active_away hd))).glue
      (render_idle g l η _) disjoint_letters (Board.ready g l hB hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
