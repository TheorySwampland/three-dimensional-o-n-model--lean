module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Ordinary.Plate

/-! The common spatial rescaling of the original child sites agrees exactly with the unperturbed parent layout. -/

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
open Stress.Fixed.Construction.Mesh.Root
open Letter.Period.Magnetic.Report (tile)
open Rebase (Inside)
open Turn
open Raise (Covered)
open Board (available vacant)
open Roster (Words)
open Parent (address)
open Report (zone)
open Letter.Period.Magnetic.Packing (Grid)

variable {t : ℝ} (z : Site) (b₀ : Gap.Physical.Block F m u t)

local notation "J" => (zone m t)
local notation "c" => (Subtype.mk r g.geometry.step : Critical.Spacing)

include l in
theorem moved_site (i : Grid m) (p : Item) :
    moved F m (act (r • embed (address z i),c) p) =
      act (r • embed z,c) (act (Report.center i,tile F m 0) p) := by
  have he : (c) = l.down.factor := Subtype.ext l.spacing
  rw [he]
  have hh := congrArg (Placement.shift (r • embed z)) (Parent.idle_position l z i p)
  simpa only [moved,Parent.position,act,Parent.shift_shift,neg_add_cancel] using hh

def ordinary (z : Site) (x : Sample F u (r*(1/2+δ)) r B) : ↥(zone m t) → Slot.Local F u :=
  fun i => x (.letter (address z i.val))

def seats (z : Site) (slots : Finset (Grid m)) := (slots.image (address z)).image Port.letter

theorem seat_nodes (x : Sample F u (r*(1/2+δ)) r B) :
    nodes (Ordinary.pointAt g l z (b₀.placed (ordinary z x))).val =
      trace g (moved F m) x (seats z J) := by
  rw [Ordinary.point_family,Initial.Place.nodes (r • embed z,c),trace]
  ext y
  rw [mem_image,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,hi⟩ := (b₀.nodes_placed _ a).mp ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    refine ⟨act (r • embed (address z i.val),c) p,mem_biUnion.mpr ⟨.letter (address z i.val),
      mem_image_of_mem _ (mem_image_of_mem _ i.property),?_⟩,moved_site g l z i.val p⟩
    rw [graph,Initial.Place.nodes (r • embed (address z i.val),c)]
    exact mem_image_of_mem _ hp
  rintro ⟨a,ha,rfl⟩
  obtain ⟨j,hj,ha⟩ := mem_biUnion.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  rw [graph,Initial.Place.nodes (r • embed (address z i),c)] at ha
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  exact ⟨_,(b₀.nodes_placed _ _).mpr ⟨⟨i,hi⟩,mem_image_of_mem _ hp⟩,(moved_site g l z i p).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
