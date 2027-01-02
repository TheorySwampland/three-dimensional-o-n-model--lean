module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Coefficient

/-! Read only histories with a label outside the chosen set. A label can be created by an explicit letter or a subsequent inverse operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (drop drop_point)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a : Wide} {n i j k l : ℕ} {h : RoomFor r u v u X Y V}
    {D : Bare F u r X η θ B} {E : Bare F u r V η θ C}
    {P : ℕ → N (Mark F u r X)} {Q : ℕ → N (Mark F u r V)} {S : Space F v r Y}
    (ha : η.val < a.val) (hb : a.val < θ.val)

set_option maxHeartbeats 1000000

def escape (X : Finset Site) (f : Reading (Fiber F u r V)) : Reading (Mark F u r V) :=
  fun a j => N.pre Prod.snd measurable_snd (f a j) - mask X (f a j)

theorem escape_apply (X : Finset Site) (f : Reading (Fiber F u r V)) (a : Wide) (j : ℕ)
    (w : Mark F u r V) :
    escape X f a j w = if w.1 ⊆ X then 0 else f a j w.2 := by
  rw [escape,← Table.eval_apply,map_sub,Table.eval_apply,Table.eval_apply,
    N.pre_apply,mask_apply,stamp]
  split
  · rw [one_mul,sub_self]
  rw [zero_mul,sub_zero]

theorem separated (D : Record F (Mark F u r V) a θ C V)
    (T : Reading (Mark F u r V)) (f : Reading (Fiber F u r V))
    (he : ∀ j, T a j = N.pre Prod.snd measurable_snd (f a j))
    (Q : ℕ → N (Mark F u r V)) (t : ℝ) (X : Finset Site) (m : ℕ) :
    remainder D T Q t m - remainder D (escape X f) Q t m =
      remainder D (screened X f) Q t m := by
  have hh (j : ℕ) : T a j = escape X f a j + screened X f a j := by
    rw [he,screened,escape,sub_add_cancel]
  cases m with
  | zero => simp only [remainder,sub_zero]
  | succ m =>
    simp only [remainder,partRead,Precision.Shuffle.splitAt,hh,map_add,mul_add,
      sum_add_distrib,add_div,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
