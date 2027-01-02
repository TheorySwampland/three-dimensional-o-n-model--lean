module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Terminal

/-! Lowering the separate prices and then compensating for the join gives the same weight as a single lowering on the joined diagram. -/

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

theorem chargeAt_eq (p : Left × Right) :
    Slot.price F a.val p.1.2.2.val * Slot.price F a.val p.2.2.2.val * chargeAt a p =
      Slot.price F a.val (assemble h p).2.2.val := by
  rw [chargeAt,RoomFor.factor,mul_div_cancel₀ _
    (mul_ne_zero (price_pos _ _ _).ne' (price_pos _ _ _).ne')]
  rfl

theorem chargeAt_damp (b : Wide) {t : ℝ} (ht : b.val = a.val - t) (p : Left × Right) :
    damp F t p.1.2.2.val * damp F t p.2.2.2.val * chargeAt b p =
      chargeAt a p * damp F t (assemble h p).2.2.val := by
  apply mul_left_cancel₀ (mul_pos (price_pos F a.val p.1.2.2.val)
    (price_pos F a.val p.2.2.2.val)).ne'
  rw [← mul_assoc,← mul_assoc _ (chargeAt a p),
    chargeAt_eq h a p,mul_mul_mul_comm _ _ (damp ..),price_damp,price_damp,price_damp,
    ← ht,chargeAt_eq h b p]

def functional (T : Table.Map Both) : N Both →ₗ[ℝ] ℝ where
  toFun x := N.eval _ x T
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

def atTest (n k : ℕ) (f : N Both →ₗ[ℝ] ℝ) : Prop :=
  ∃ T, symmetric (R.level n k) T ∧ f = functional T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
