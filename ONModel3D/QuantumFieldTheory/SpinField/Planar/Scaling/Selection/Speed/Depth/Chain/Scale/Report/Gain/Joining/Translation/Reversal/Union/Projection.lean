module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Full

/-! Regroup the two occupation conditions inside the product functional. No assumption on a density of the state measure is needed. -/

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

open Activation.Record (part)

theorem occupied_pair (h : RoomFor r u u u X Y (X ∪ Y))
    (hd : Disjoint X Y) (a : Wide) (f : Table.Map Both) (v : N Left) (w : N Right) :
    N.eval _ (N.product v w) (dual h a (filled f)) =
      N.eval _ (N.product (part tracked measurable_tracked X v)
        (part tracked measurable_tracked Y w)) (dual h a f) := by
  rw [N.eval_product,N.eval_product,← filled_eval]
  refine congrArg (N.eval _ v) (Table.ext fun p => ?_)
  rw [N.average_apply,filled_apply,N.average_apply,← filled_eval,← smul_eq_mul,← map_smul]
  refine congrArg (N.eval _ w) (Table.ext fun q => ?_)
  have hz (c : ℝ) (g : Table.Map Right) : (c • g) q = c * g q := rfl
  rw [N.slice_apply,dual_apply,filled_apply,hz,filled_apply,N.slice_apply,dual_apply]
  by_cases hp : tracked p = X <;> by_cases hq : tracked q = Y <;>
    simp only [filled_assemble h hd,hp,hq,and_self,false_and,and_false,
      ite_true,ite_false,one_mul,zero_mul,mul_zero]

theorem Glued.part (hd : Disjoint X Y) (h₀ : Glued h a x y z) :
    Glued h a (fun n => part tracked measurable_tracked X (x n))
      (fun n => part tracked measurable_tracked Y (y n))
      (fun n => part tracked measurable_tracked (X ∪ Y) (z n)) := by
  intro l f hf
  rw [← filled_eval,h₀ l _ (filled_symmetric a hf)]
  exact sum_congr rfl fun _ _ => occupied_pair h hd a f _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
