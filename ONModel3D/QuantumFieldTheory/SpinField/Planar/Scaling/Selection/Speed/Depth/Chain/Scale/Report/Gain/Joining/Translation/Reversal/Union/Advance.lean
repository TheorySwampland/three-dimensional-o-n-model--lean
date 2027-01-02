module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Probe

/-! The local insertion takes every legal symmetric reading at the next width back to a legal reading at the current width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Circuit.Board (RoomFor)
open Mark.Tree (nodes)
open scoped Classical
variable {κ I Z J B : Type} {F : Frame κ} {u r : ℝ} {X Y W : Finset Site}
    (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
local notation "Left" => State I Z F u r X
local notation "Right" => State J B F u r Y
local notation "Both" => State I Z F u r (combinedSet X Y)
open Acceleration.Start (Channel damp price_damp width_lower width_upper width_zero)
open Slot (price price_pos)
open Activation.Record.Union (tensor parallel split idle combine rate rows rows_run rows_push)
variable {η θ : Wide} {D₀ D₁ D₂ : ℝ} {k n p q : ℕ}
    (D : Record F (State I Z F u r X) η θ D₀ W)
    (E : Record F (State J B F u r Y) η θ D₁ W)
    (R : Record F (State I Z F u r (X ∪ Y)) η θ D₂ W)
set_option maxHeartbeats 400000
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
variable {D E R h} (s : Separate h D E R)
include s

theorem Separate.step (hk : k < n) (i : ℕ) (f : N Both →ₗ[ℝ] ℝ)
    (hf : atTest R n (k+1) f) :
    atTest R n k (f.comp ((R.operation n).insert k i).toLinearMap) := by
  obtain ⟨T,hT,rfl⟩ := hf
  apply s.probe_of_point
  · change Tested (fun x => N.eval _ ((R.operation n).insert k i x) T)
    have hl : k < max n W.card := hk.trans_le (le_max_left ..)
    simp only [Record.operation,dite_eq_left hl,Channel.push_eval]
    exact ⟨_,fun _ => rfl⟩
  intro x y hl ht hn
  change N.eval _ ((R.operation n).insert k i (R.atom _ x)) T =
    N.eval _ ((R.operation n).insert k i (R.atom _ y)) T
  rw [R.insert_atom hk,R.insert_atom hk]
  simp only [map_smul,_root_.smul_apply,smul_eq_mul,s.joined]
  exact s.symmetric _ (width_lower ..) (width_upper ..) i T hT x y hl ht hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
