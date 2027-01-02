module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Damp

/-! When the passive radius differs from the active radius, the compensation still uses the price of the literal joined graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u v u X Y V) (D : Bare F u r X η θ B) (E : Bare F u r V η θ C)
local notation "Active" => Mark F u r X
local notation "Fixed" => Fiber F v r Y
local notation "Both" => Mark F u r V
set_option maxHeartbeats 500000
open Acceleration.Start (drop damp_bound measurable_damp)
open Shield.Frontier.Letter.Activation.Record.Union (tensor tensor_product)
variable {D E}
    {P P' : N (Mark F u r X)} {Q Q' : N (Mark F u r V)} {S : Space F v r Y}

theorem factor_eq (a : Wide) (x : Fiber F u r X) (y : Fixed) :
    Slot.price F a.val x.val * Slot.price F a.val y.val * RoomFor.factor a (x,y) =
      Slot.price F a.val (h.joined (x,y)).val := by
  rw [RoomFor.factor,mul_div_cancel₀ _
    (mul_ne_zero (price_pos _ _ _).ne' (price_pos _ _ _).ne')]
  rfl

theorem damp_factor (a b : Wide) (x : Fiber F u r X) (y : Fixed) :
    RoomFor.factor b (x,y) * damp F (b.val-a.val) (h.joined (x,y)).val =
      (damp F (b.val-a.val) x.val * damp F (b.val-a.val) y.val) * RoomFor.factor a (x,y) := by
  apply mul_left_cancel₀ (mul_pos (price_pos F b.val x.val) (price_pos F b.val y.val)).ne'
  rw [← mul_assoc,← mul_assoc _ _ (RoomFor.factor a (x,y)),factor_eq h b x y,
    mul_mul_mul_comm _ _ (damp ..),price_damp,price_damp,price_damp,sub_sub_cancel,
    factor_eq h a x y]

theorem Accord.transition (hab : a.val ≤ b.val)
    (L : Channel Active Active B) (J : Channel Both Both C)
    (ht : ∀ f, Legal X a f → Legal X b (J.testTable f))
    (he : ∀ f, Legal X a f → ∀ x : Active, ∀ y : Fixed,
      RoomFor.factor b (x.2,y) * N.eval _ (J.run (x.1,h.joined (x.2,y))) f =
        N.eval _ (N.product (L.run x) ((lower hab).run y)) (dual h a f))
    (h₀ : Accord h b P S Q) :
    Accord h a (L.push P) (drop F v r Y hab S) (J.push Q) := by
  intro f hf
  rw [Channel.push_eval,h₀ _ (ht f hf),← lower_push,← tensor_product]
  rw [Channel.push_eval]
  refine congrArg _ (Table.ext fun w => ?_)
  rw [dual_apply]
  exact he f hf w.1 w.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
