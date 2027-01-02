module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Empty

/-! A terminal packet has no unread ordinary inputs after the vacuum sum, while every active measure stays on its own support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Slot (Mass)
open Support (Space Fiber)
open Roster (Words)
open Raise (Touched)
open Board (available)
open Parent (Length Entries)
open Cluster (site)
open Translation.Packet (packets mem_packets empty_packet)
open Exterior (Reading)
open scoped Classical

variable {κ C : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ} {B X : Finset Site}
    {E : Finset (Finset Site)} (g : Cluster.Scheme F u r H δ m n)
    (l : Length F u r δ) (η : Wide) (hB : B ⊆ X)
    (hd : E ∈ packets H (available H X B))
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (Q : Space F (r*(1/2+δ)) r X →L[ℝ] ℝ)

local notation "v₀" => r*(1/2+δ)
local notation "E₀" => And.right (mem_packets.mp hd)
local notation "V₀" => Board.vacant X B E
local notation "T₀" => Board.RoomFor.restrictLeft (Board.ready g l hB hd) η Q
set_option maxHeartbeats 1250000

variable [Fintype C] (pad : C) (hw : ∑ c, W c = Report.vacuum F u η)

include hw in
theorem drop (x : Space F (v₀) r (B ∪ Register.support E)) :
    (∑ c, Q ((Board.ready g l hB hd).glue η x
      (Raise.idle g η l.small l.lattice W V₀ c))) = T₀ x := by
  unfold Board.RoomFor.glue
  rw [← map_sum,← map_sum,← map_sum,Board.idle_empty g l η W V₀ hw]
  rfl

include hw pad in
theorem collapse (prior : Words C B → Space F (v₀) r B) (k : ℝ) :
    Board.part g l η hB prior d W Q (fun _ => k) hd =
      ∑ z, ∑ y, T₀ ((Board.active_room g (Board.active_away hd)).glue η
        (prior z) (Raise.active g η E₀ d y)) * k := by
  rw [Board.part,Arrival.word_sum hB hd pad]
  refine sum_congr rfl fun z _ => sum_congr rfl fun y _ => ?_
  rw [← sum_mul,← drop g l η hB hd W Q hw]
  refine congrArg (· * k) (sum_congr rfl fun c _ => ?_)
  obtain ⟨h₁,h₂,h₃⟩ := Arrival.divide_symm hB hd pad z y c
  rw [Board.board,h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
