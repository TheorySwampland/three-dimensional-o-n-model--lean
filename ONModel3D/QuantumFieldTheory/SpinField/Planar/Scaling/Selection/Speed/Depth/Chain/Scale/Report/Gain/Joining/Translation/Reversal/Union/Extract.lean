module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Final

/-! Apply the terminal linear test after lowering the measured history. The same test can be applied to the final coefficient before comparing price schedules. -/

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
open Precision.Shuffle (splitAt follows coefficient series merge_zero)
variable {D E R h}
    {x : ℕ → N (State I Z F u r X)} {y : ℕ → N (State J B F u r Y)}
    {z : ℕ → N (State I Z F u r (X ∪ Y))}

theorem extracts {W₀ : Type} [MeasurableSpace W₀]
    (L : Record F W₀ η θ D₀ W) (v : ℕ → N W₀)
    (f : N W₀ →ₗ[ℝ] ℝ) (n : ℕ) :
    Precision.Shuffle.coefficient 1 (fun k => f.comp (L.exit n k)) (L.history v n) n =
      f (L.reverse v n) := by
  simp only [Record.reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,Precision.Shuffle.evaluate,
    splitAt,LinearMap.comp_apply,map_sum,map_smul]

theorem recovered_part {W₀ : Type} [MeasurableSpace W₀]
    (L : Record F W₀ η θ D₀ W) (v : ℕ → N W₀) (hl : L.closed) (hk : k ≤ n) :
    Precision.Shuffle.coefficient 1 (L.exit n) (L.history v n) k = L.reverse v k := by
  have hp : L.physical v 1 n = L.history v n := by
    funext l j i
    rw [Record.physical,one_pow,one_smul]
  simpa only [hp,one_pow,one_smul] using L.recovered v 1 hl hk

theorem history_follows {W₀ : Type} [MeasurableSpace W₀]
    (L : Record F W₀ η θ D₀ W) (v : ℕ → N W₀) (n l : ℕ) :
    follows n (L.operation n) (L.history v n l) := by
  intro k _ m
  rw [Record.history]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
