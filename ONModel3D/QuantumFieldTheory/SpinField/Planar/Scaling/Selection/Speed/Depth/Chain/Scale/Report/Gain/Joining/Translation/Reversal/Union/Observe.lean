module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Exit

/-! Include the terminal functional in the shuffle law, so the coefficient identity makes no assertion on ordered measures. -/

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

def paired (f : Table.Map Both) : N Left →ₗ[ℝ] N Right →ₗ[ℝ] ℝ where
  toFun x := ((functional f).comp (combineAt h a).toLinearMap).comp (N.product x).toLinearMap
  map_add' x y := by
    ext1 z
    change N.eval _ (combineAt h a (N.product (x+y) z)) _ = _ + _
    rw [map_add,_root_.add_apply,map_add,map_add]
    rfl
  map_smul' c x := by
    ext1 z
    change N.eval _ (combineAt h a (N.product (c • x) z)) _ = _
    rw [map_smul,_root_.smul_apply,map_smul,map_smul]
    rfl

variable {D E R h} (s : Separate h D E R)
include s in
theorem Separate.preserves (n : ℕ) (f : Table.Map Both) :
    Precision.Shuffle.Preserves (thread h D E R n) (D.exit n) (E.exit n)
      (fun k => (functional f).comp (R.exit n k)) (paired h η f) n := by
  refine ⟨?_⟩
  intro p q hpq x y
  change N.eval _ (R.exit n _ (thread h D E R n p q x y)) f =
    N.eval _ (combineAt h η (N.product (D.exit n p x) (E.exit n q y))) f
  rw [thread_apply,Record.Union.combine_eval,s.end_pair,exit_shift D hpq,Nat.add_comm p q,
    exit_shift E (show q+p ≤ n by omega)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
