module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Touched
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Retained

/-! The initial retained point, all selected clusters and the remaining letters form the original board term for each packet. -/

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
open Precision.Circuit.Action (Atom Port Uses Input Rendered)
open Register (lattice)
open Translation.Packet (packets mem_packets)

variable {H δ : ℝ} {m n : ℕ} {B : Finset Site} {D : Finset (Finset Site)}
    (g : Cluster.Scheme F u r H δ m n) (η : Wide)

local notation "v₀" => r*(1/2+δ)
set_option maxHeartbeats 1100000

variable {T : Finset Site}
    (a : ∀ X : Finset Site, X ⊆ T → Space F (r*(1/2+δ)) r X)
    (z : Input F u (r*(1/2+δ)) r B)

open Roster (Words)
open Board (available)
open Parent (Entries)
variable {A : Type} [Fintype A] (l : Parent.Length F u r δ)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Slot.Mass F u) (x : Words A T)

variable {g η a d x}

omit [Fintype A] in
theorem cut_board (hs : Splits g η a)
    (hu : Same η (a ∅ (empty_subset T)) (Support.point η (Support.unit F (v₀) r ∅)))
    (hd : D ∈ packets H (available H T ∅))
    (he : ∀ X ∈ D, ∀ hx : X ⊆ T, Same η (a X hx) (d X (subword hx x)))
    (j : RoomFor r (v₀) (r*u) (v₀) (Register.support D) (T \ Register.support D) T) :
    Same η (j.glue η (a (Register.support D) j.fst)
      (Precision.Raise.idle g η l.small l.lattice W (T \ Register.support D) (outsideWord j.snd x)))
      (Board.board g l η (empty_subset T) hd
        (fun _ : Words A ∅ => Support.point η (Support.unit F (v₀) r ∅)) d W x) :=
  retain (empty_union _).symm (Board.active_room g (Board.active_away hd))
    j (Board.ready g l (empty_subset T) hd) η (occupied_factors hs hu hd he)
    (fun U h => Precision.Raise.idle g η l.small l.lattice W U (outsideWord h x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
