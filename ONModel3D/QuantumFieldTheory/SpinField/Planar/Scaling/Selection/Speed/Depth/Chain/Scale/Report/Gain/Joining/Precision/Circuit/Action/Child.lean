module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Position

/-! Read all ordinary children through the true fixed block, retaining the exact list of input slots and their physical shadows. -/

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

def original (x : Input F u (r*(1/2+δ)) r B) :=
  b₀.build η g.protect (fun i => x (.letter (address z i.val)))

def child (x : Input F u (r*(1/2+δ)) r B) :=
  Ordinary.plate g l z η (original g η z b₀ x)

theorem original_slots :
    Uses (seats z J) (original g η z b₀ (B := B)) := by
  let e (i : ↥J) := Port.letter (address z i.val)
  have he : univ.image e = seats z J := by
    ext y
    rw [mem_image,seats,image_image,mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩; exact ⟨_,i.property,rfl⟩
    rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,mem_univ _,rfl⟩
  rw [← he]
  have hi : Function.Injective e := fun _ _ h =>
    Subtype.ext (Parent.injective z (Port.letter.inj h))
  exact singleton (P := Atom F u (v₀) r B) e hi (E := fun _ => Slot.Local F u)
    (p := fun i x => x (e i)) (fun i => Uses.slot (e i)) (b₀.build η g.protect)
    (fun T ht x i => b₀.tested g.protect ht x i)

theorem child_slots :
    Uses (seats z J) (child g l η z b₀ (B := B)) := by
  have hu := original_slots g η z b₀ (B := B)
  refine ⟨fun x y h => congrArg (Ordinary.plate g l z η) (hu.only x y h),?_⟩
  intro x i hi T ht
  obtain ⟨q,hq⟩ := Ordinary.tested_plate g l z η ht
  let T' := (N.eval (Slot.Local F u)).flip q
  have ht' : Tested T' := ⟨q,fun _ => rfl⟩
  obtain ⟨p,hp⟩ := hu.test x i hi _ ht'
  exact ⟨p,fun y => (hq _).trans (hp y)⟩

theorem render_child :
    Rendered g η (moved F m) (seats z J) (child g l η z b₀ (B := B)) := by
  refine ⟨child_slots g l η z b₀,fun x => ?_⟩
  refine ⟨_,?_,seat_nodes g l z b₀ x⟩
  change Ordinary.plate g l z η (b₀.build η g.protect
    (fun i => Slot.point η (ordinary z x i))) = _
  rw [b₀.point_build,Ordinary.plate_point]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
