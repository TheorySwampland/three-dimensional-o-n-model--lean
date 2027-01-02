module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Assemble

/-! The price ratio is paid by the same kernel in the product and in the pulled-back test. -/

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

def chargeAt (p : Left × Right) := RoomFor.factor a (p.1.2.2,p.2.2.2)

theorem measurable_chargeAt : Measurable
    (chargeAt (I := I) (Z := Z) (J := J) (B := B) (F := F)
      (X := X) (Y := Y) (u := u) (r := r) a) :=
  (RoomFor.measurable_factor a).comp
    (((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_snd).comp measurable_snd))

theorem chargeAt_le (p : Left × Right) : |chargeAt a p| ≤ 1 := RoomFor.factor_le a _

def dual (f : Table.Map Both) : Table.Map (Left × Right) :=
  N.pull (assemble h) (chargeAt a) (measurable_assemble h) (measurable_chargeAt a)
    zero_le_one (chargeAt_le a) f

theorem dual_apply (f : Table.Map Both) (x : Left) (y : Right) :
    dual h a f (x,y) = RoomFor.factor a (x.2.2,y.2.2) * f (assemble h (x,y)) :=
  N.pull_apply ..

def combineAt : N (Left × Right) →L[ℝ] N Both :=
  N.push (assemble h) (chargeAt a) (measurable_assemble h) (measurable_chargeAt a)
    zero_le_one (chargeAt_le a)

theorem combine_eval (f : Table.Map Both) (μ : N (Left × Right)) :
    N.eval _ (combineAt h a μ) f = N.eval _ μ (dual h a f) :=
  N.eval_push ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
