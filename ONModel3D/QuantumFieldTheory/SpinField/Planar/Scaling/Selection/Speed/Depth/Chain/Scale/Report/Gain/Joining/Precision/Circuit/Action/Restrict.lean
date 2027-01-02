module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action.Sheet

/-! A retained branch reads its actual subword. Its normal measure is unchanged by any update outside that subword. -/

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

variable {C : Type} (hB : B ⊆ X) (hd : D ∈ packets H (available H X B))
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d : Parent.Entries C F (r*(1/2+δ)) r) (W : C → Slot.Mass F u) (x : Words C U)
    (pad : C) (hX : X ⊆ U)

theorem restricted :
    sheet g l η hB hd (data (hB.trans hX) old d W x pad) =
      Board.board g l η hB hd old d W (Roster.pull hX x) := by
  rw [← sheet_data g l η hB hd old d W (Roster.pull hX x) pad]
  refine (sheet_slots g l η hB hd).only _ _ ?_
  intro j hj
  rcases mem_union.mp hj with hj|hj
  · rcases mem_union.mp hj with hj|hj
    · obtain rfl := mem_singleton.mp hj
      rfl
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hj
    refine congrArg (d Y) (funext fun i => ?_)
    have hy := Board.active_inside hd (Register.subset_support hY i.property)
    rw [dite_eq_left (hX hy),dite_eq_left hy]
    rfl
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have he : y ∈ X := (mem_sdiff.mp hy).1
  refine congrArg W ?_
  rw [dite_eq_left (hX he),dite_eq_left he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Action
end
