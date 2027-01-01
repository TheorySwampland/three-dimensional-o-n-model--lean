module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Assembly

/-! Expose the complete layer as an operation on its exact physical slots. Activated inputs can carry arbitrary values at the unused labels. -/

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

open Board (available vacant)
open Translation.Packet (packets mem_packets)
open Roster (Words pull)

variable (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))

def sheet (z : Input F u (v₀) r B) : Space F (v₀) r U :=
  (Board.ready g l hB hd).glue η
    ((Board.active_room g (Board.active_away hd)).glue η (z .old)
      (active g η (mem_packets.mp hd).2 z))
    (idle g l η (vacant U B D) z)

def bundle (D : Finset (Finset Site)) (Y : Finset Site) :=
  ({Port.old} ∪ D.image Port.group) ∪ Y.image Port.letter

theorem disjoint_letters :
    Disjoint ({Port.old} ∪ D.image Port.group) (Y.image Port.letter) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨y,_,rfl⟩ := mem_image.mp hj
  rcases mem_union.mp hi with hi|hi
  · cases mem_singleton.mp hi
  obtain ⟨X,_,he⟩ := mem_image.mp hi
  cases he

theorem disjoint_old : Disjoint {Port.old} (D.image Port.group) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain rfl := mem_singleton.mp hi
  obtain ⟨X,_,he⟩ := mem_image.mp hj
  cases he

theorem sheet_slots :
    Uses (bundle D (vacant U B D)) (sheet g l η hB hd) :=
  join η (Board.ready g l hB hd)
    (join η (Board.active_room g (Board.active_away hd)) (Uses.slot (P := Atom F u (v₀) r B) Port.old)
      (active_slots g η (mem_packets.mp hd).2) disjoint_old)
    (idle_slots g l η _) disjoint_letters

variable {C : Type} (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Parent.Entries C F (r*(1/2+δ)) r) (W : C → Slot.Mass F u) (x : Words C U)
    (pad : C)

def data (pad : C) : Input F u (r*(1/2+δ)) r B :=
  packed (old (pull hB x))
    (fun X => d X (fun i => if hi : i.val ∈ U then x ⟨i.val,hi⟩ else pad))
    (fun z => W (if hz : z ∈ U then x ⟨z,hz⟩ else pad))

theorem sheet_data :
    sheet g l η hB hd (data hB old d W x pad) = Board.board g l η hB hd old d W x := by
  have ha : active g η (mem_packets.mp hd).2 (data hB old d W x pad) =
      Raise.active g η (mem_packets.mp hd).2 d (Board.touches hd x) := by
    refine congrArg ((Raise.occupied g _).product η g.protect (g.room.trans_lt g.small))
      (funext fun i => ?_)
    refine congrArg (d _) (funext fun z => ?_)
    exact dite_eq_left (Board.active_inside hd
      (Register.subset_support ((mem_packets.mp hd).2.enumerate i).property z.property))
  have hb : idle g l η (vacant U B D) (data hB old d W x pad) =
      Raise.idle g η l.small l.lattice W (vacant U B D) (Board.rests B D x) := by
    refine congrArg ((Raise.ordinary g l.small l.lattice _).product η g.protect g.small)
      (funext fun i => ?_)
    refine congrArg (Support.toSingle r) (congrArg W ?_)
    exact dite_eq_left (mem_sdiff.mp (((vacant U B D).equivFin.symm i).property)).1
  rw [sheet,ha,hb]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
