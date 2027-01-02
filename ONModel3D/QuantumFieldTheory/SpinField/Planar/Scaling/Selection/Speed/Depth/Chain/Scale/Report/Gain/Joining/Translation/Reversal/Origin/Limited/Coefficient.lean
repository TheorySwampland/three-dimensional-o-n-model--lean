module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Coefficient

/-! The reduction to active sites is compatible with the signed Duhamel recursion, including its shifted denominator. -/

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

open Route.Trace (enlarge measurable_enlarge)
open Precision.Shuffle (splitAt sign)
variable {A : Type} [Fintype A] {s : A → Space F v r Y}
    {Q₁ : A → ℕ → N (Mark F u r V)} {f : Reading (Fiber F u r V)}
    (hc : Passive.Compatible h D E) (hd : D.Natural) (he : E.Natural)
    (hp : ∀ y l, Passive.Accord h θ (P l) (s y) (Q₁ y l))
    (hs : ∑ y, s y = point θ (unit F v r Y)) (hf : ∀ j, Symmetric a (f a j))

def screened (X : Finset Site) (f : Reading (Fiber F u r V)) : Reading (Mark F u r V) :=
  fun a j => mask X (f a j)

def clipped (hX : X ⊆ V) (f : Reading (Fiber F u r V)) : Reading (Mark F u r X) :=
  fun a j => mask X (N.pre (enlarge hX) (measurable_enlarge hX) (f a j))

include hc hd he hp hs hf

theorem fold_part (l m : ℕ) :
    (∑ y, partRead (tighten (marked E) ha hb) (screened X f) (Q₁ y) l m) =
      partRead (tighten (marked D) ha hb) (clipped h.fst f) P l m := by
  unfold partRead splitAt
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,sum_comm]
  refine congrArg (sign k * ·) (sum_congr rfl fun i _ => ?_)
  exact fold_exit ha hb hc hd he hp hs (hf _) l k i

theorem fold_remainder (t : ℝ) (m : ℕ) :
    (∑ y, remainder (tighten (marked E) ha hb) (screened X f) (Q₁ y) t m) =
      remainder (tighten (marked D) ha hb) (clipped h.fst f) P t m := by
  cases m with
  | zero => simp only [remainder,sum_const_zero]
  | succ m =>
    simp only [remainder,splitAt]
    rw [← mul_sum,sum_comm]
    refine congrArg (t^(m+1) * ·) (sum_congr rfl fun l _ => ?_)
    rw [← sum_div,fold_part ha hb hc hd he hp hs hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
