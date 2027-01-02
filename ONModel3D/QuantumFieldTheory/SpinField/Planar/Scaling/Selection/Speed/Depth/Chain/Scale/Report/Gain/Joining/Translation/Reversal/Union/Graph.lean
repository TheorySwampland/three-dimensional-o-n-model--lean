module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Activation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality

/-! Forgetting the private observer commutes with tested gluing. This operation retains the statistical coefficient of every division of the total degree. -/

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
open Translation.Reversal.Direct.Stack (Same Symmetric)
open Acceleration.Support (Space)

def onlyGraph (T : Table.Map (Fiber F u r X)) : Table.Map Left :=
  N.pre (fun w => w.2.2) (measurable_snd.comp measurable_snd) T

theorem onlyGraph_symmetric {T : Table.Map (Fiber F u r X)} (hT : Symmetric a T) :
    symmetric a (onlyGraph (I := I) (Z := Z) T) := by
  intro x y _ _ he
  rw [onlyGraph,N.pre_apply,N.pre_apply]
  exact hT x.2.2 y.2.2 he

theorem glue_graphs (h : RoomFor r u u u X Y (X ∪ Y)) (a : Wide)
    (T : Table.Map (Fiber F u r (X ∪ Y))) (P : N Left) (Q : N Right) :
    N.eval _ (N.product P Q) (dual h a (onlyGraph T)) =
      N.eval _ (h.glue a (graphs P) (graphs Q)) T := by
  rw [RoomFor.glue,RoomFor.fuse,N.eval_push,graphs,graphs,
    N.eval_product,N.eval_product,N.eval_reindex]
  refine congrArg (N.eval _ P) (Table.ext fun w => ?_)
  rw [N.pre_apply,N.average_apply,N.average_apply,N.eval_reindex]
  refine congrArg (N.eval _ Q) (Table.ext fun z => ?_)
  rw [N.slice_apply,dual_apply,onlyGraph,N.pre_apply,N.pre_apply,N.slice_apply,N.pull_apply]
  rfl

theorem Glued.graphs (h₀ : Glued h a x y z) (n : ℕ) :
    Same a (graphs (z n)) (∑ i ∈ range (n+1), h.glue a (graphs (x i)) (graphs (y (n-i)))) := by
  intro T hT
  have he := h₀ n (onlyGraph T) (onlyGraph_symmetric a hT)
  rw [map_sum,_root_.sum_apply]
  refine (N.eval_reindex ..).trans (he.trans (sum_congr rfl fun _ _ => glue_graphs h a T _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
