module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Tilt.Child.Input

/-! The full child word reading includes exactly the price of the prescribed word and the original conditional numerator on its complement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child

open Finset Reference
open Translation (Tilt Positive)
open Precision.Chart (exposed)
open Recovery.Letter (Word)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Monomial (touch conditioned)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} {S : Finset Site}
    (T : Tilt (Word A m)) (t : ℝ) (p : ↥S → Word A m)

omit [Nonempty A] in
theorem exposed_entry (x : ↥T.zone → Word A m) :
    exposed T t T.zone x = entries T.base T.zone x := by
  unfold exposed
  rw [expect_word (V := T.zone) (F := fun w => if w = x then (1:ℝ) else 0)
    (fun w => by simp [Precision.Chart.cell,Precision.Chart.outside])]
  simp [Meet.Mixing.mean]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem entire (h : Positive T t) (x : ↥T.zone → Word A m) :
    Translation.Attach.sheet T t T.zone x =
      ((∏ i, Mask.factor T t T.zone i x : ℝ) : ℂ) := by
  have he : T.zone.restrict (Translation.complete T.zone x) = x := by
    funext i
    change Translation.complete T.zone x i.val = _
    rw [Translation.complete,dite_eq_left i.property]
  rw [Normalize.sheet_eq,h.real,Precision.Chart.weight_eq h Subset.rfl,he]
  rfl

theorem marked_full (h : Positive T t) (hs : S ⊆ T.zone) :
    (marked T t p T.zone : ℂ) = touch T S p t * conditioned T S p t := by
  rw [marked,visible,Mask.read,Complex.ofReal_sum,conditioned,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [exposed_entry,Complex.ofReal_mul,← entire T t h x,Monomial.split_sheet T hs,
    symbol,Monomial.pin]
  by_cases he : forgetWord T S x = p
  · rw [ite_eq_left he,ite_eq_left he,he,mul_one,mul_left_comm]
  rw [ite_eq_right he,ite_eq_right he,mul_zero,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero]

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem touch_real (h : Positive T t) (hs : S ⊆ T.zone) :
    touch T S p t = ((touch T S p t).re : ℂ) := by
  have he : touch T S p t = ((∏ i, Precision.Chart.price T t i.val (p i) : ℝ) : ℂ) := by
    rw [touch,Complex.ofReal_prod]
    refine prod_congr rfl fun i _ => ?_
    apply Complex.ext
    · rfl
    simp [(h i.val (hs i.property) (p i)).1]
  rw [he,Complex.ofReal_re]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Child
end
