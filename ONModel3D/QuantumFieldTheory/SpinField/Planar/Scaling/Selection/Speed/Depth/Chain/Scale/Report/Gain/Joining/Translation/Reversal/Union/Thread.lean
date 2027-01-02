module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Interleave

/-! At level p+q the two inputs have undergone each other's price changes before joining. -/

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

def thread (n p q : ℕ) : N Left →ₗ[ℝ] N Right →ₗ[ℝ] N Both where
  toFun x := (combineAt h (R.level n (p+q))).toLinearMap.comp (combine D E n p q x)
  map_add' x y := by
    ext1 z
    simp only [LinearMap.comp_apply,map_add,LinearMap.add_apply]
  map_smul' c x := by
    ext1 z
    simp only [LinearMap.comp_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]

theorem thread_apply (n p q : ℕ) (x : N Left) (y : N Right) :
    thread h D E R n p q x y =
      combineAt h (R.level n (p+q)) (combine D E n p q x y) := rfl

theorem thread_zero (n : ℕ) (x : N Left) (y : N Right) :
    thread h D E R n 0 0 x y = combineAt h θ (N.product x y) := by
  rw [thread_apply,Record.Union.combine_eval,D.shift_zero,E.shift_zero,
    show R.level n (0+0) = θ from width_zero ..]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
