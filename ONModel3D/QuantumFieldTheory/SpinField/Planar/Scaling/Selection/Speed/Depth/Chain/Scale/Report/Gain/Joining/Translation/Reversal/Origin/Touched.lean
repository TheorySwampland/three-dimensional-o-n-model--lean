module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Place

/-! At each occupied site the board uses the restriction of the same initial word. -/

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

def occupiedInput : Input F u (v₀) r ∅ :=
  Action.packed 0 (fun X => if h : X ⊆ T then d X (subword h x) else 0) (fun _ => 0)

variable {g η a d x}

omit [Fintype A] in
theorem occupied_factors (hs : Splits g η a)
    (hu : Same η (a ∅ (empty_subset T)) (Support.point η (Support.unit F (v₀) r ∅)))
    (hd : D ∈ packets H (available H T ∅))
    (he : ∀ X ∈ D, ∀ hx : X ⊆ T, Same η (a X hx) (d X (subword hx x))) :
    Same η (a (Register.support D) (Board.active_inside hd))
      (Precision.Raise.active g η (mem_packets.mp hd).2 d (Board.touches hd x)) := by
  have ht := Board.active_inside hd
  have hp := (mem_packets.mp hd).2
  have hz : ∀ X, ∀ hx : X ∈ D, Same η (a X ((Register.subset_support hx).trans ht))
      (occupiedInput (u := u) (δ := δ) d x (.group X)) := by
    intro X hx
    have h := (Register.subset_support hx).trans ht
    change Same η (a X h) (if hy : X ⊆ T then d X (subword hy x) else 0)
    rw [dite_eq_left h]
    exact he X hx _
  refine (occupied hs hu hp ht hz).trans ?_
  suffices heq : Action.active g η hp (occupiedInput (u := u) (δ := δ) d x) =
      Precision.Raise.active g η hp d (Board.touches hd x) by
    rw [heq]
    exact Same.refl _
  unfold Action.active Precision.Raise.active
  refine congrArg _ (funext fun i => ?_)
  have h : Cluster.site hp i ⊆ T := (Register.subset_support (hp.enumerate i).property).trans ht
  change (if hy : Cluster.site hp i ⊆ T then d _ (subword hy x) else 0) = _
  rw [dite_eq_left h]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
