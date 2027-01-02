module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Output
import Mathlib.Tactic.Ring

/-! For each switched subdomain, restore the raw child test on the actual displayed graph. The price is paid only at sites in that subdomain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset Network Network.Flow
open Recovery.Letter (Word)
open Translation (Tilt)
open Precision.Chart (exposed)
open Shield.Frontier.Letter.Activation.Record (forgetWord prescribe)
open Mask (pinFactor)
open scoped Classical

set_option maxHeartbeats 850000

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} {S : Finset Site}
    (T : Tilt (Word A m)) (t : ℝ) (p : ↥S → Word A m)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem pin_product (hs : S ⊆ T.zone) (x : ↥T.zone → Word A m) :
    (∏ i, pinFactor p i.val (x i)) = symbol T p x := by
  have he : forgetWord T S x = subword hs x := by
    funext i
    change Translation.complete T.zone x i.val = _
    rw [Translation.complete,dite_eq_left (hs i.property)]
    rfl
  rw [Mask.pin_product hs p x,symbol,he,prescribe]
  split_ifs <;> rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (O : ContinuousMultilinearMap ℝ (fun _ : ↥T.zone => E) ℝ)
    (q : ↥T.zone → Word A m → E)

def column (g : Site → Word A m → ℝ) (U : Finset Site) (i : ↥T.zone) :=
  ∑ x, ((if i.val ∈ U then Precision.Chart.price T t i.val x else 1) * g i.val x) • q i x

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem reading (hq : ∀ x : ↥T.zone → Word A m, O (fun i => q i (x i)) = exposed T t T.zone x)
    (g : Site → Word A m → ℝ) (U : Finset Site) :
    O (column T t q g U) = Mask.read (Mask.factor T t T.zone)
      (fun x => exposed T t T.zone x * ∏ i, g i.val (x i)) (Mask.visible T.zone U) := by
  unfold column
  rw [Precision.Chart.graph_sum (J := fun _ => Word A m) O q
    (fun i x => (if i.val ∈ U then Precision.Chart.price T t i.val x else 1) * g i.val x)]
  refine sum_congr rfl fun x _ => ?_
  rw [hq,prod_mul_distrib,← prod_filter]
  unfold Mask.visible Mask.factor
  ring

omit [MeasurableSingletonClass A] in
theorem marked_read (hs : S ⊆ T.zone)
    (hq : ∀ x : ↥T.zone → Word A m, O (fun i => q i (x i)) = exposed T t T.zone x)
    (U : Finset Site) : O (column T t q (pinFactor p) U) = marked T t p U := by
  rw [reading T t O q hq]
  simp only [pin_product T p hs,marked]

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem unmarked_read (hq : ∀ x : ↥T.zone → Word A m, O (fun i => q i (x i)) = exposed T t T.zone x)
    (U : Finset Site) : O (column T t q (fun _ _ => 1) U) = unmarked T t U := by
  rw [reading T t O q hq]
  simp only [unmarked,prod_const_one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
