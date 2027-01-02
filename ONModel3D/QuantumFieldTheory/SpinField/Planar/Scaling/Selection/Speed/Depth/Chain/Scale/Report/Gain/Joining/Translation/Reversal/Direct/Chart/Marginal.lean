module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Event

/-! The marginal in the trial signal uses the measured law on the chosen sites, in their original positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion

open Finset
open scoped Classical

variable {A : Type} {Y : Finset Site}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Reference MeasureTheory
open Shield.Frontier.Letter.Activation.Record (forgetWord marginal)
open Translation (event event_mean Tilt)
open Translation.Reversal.Monomial (event_eq restrict_slot)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (T : Tilt A)

theorem marginal_entries (hY : Y ⊆ T.zone) (p : ↥Y → A) :
    Shield.Frontier.Letter.Activation.Record.marginal T (entries T.base T.zone) Y p =
      entries T.base Y p := by
  let f := fun y : ↥T.zone → A => if forgetWord T Y y = p then (1:ℝ) else 0
  have hh : ∀ x, event Y p x = f (T.zone.restrict x) := by
    intro x
    rw [event_eq]
    simp only [f,restrict_slot T hY]
  rw [← event_mean,expect_word hh,Shield.Frontier.Letter.Activation.Record.marginal]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases hy : forgetWord T Y y = p <;> simp [hy,f]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Insertion
end
