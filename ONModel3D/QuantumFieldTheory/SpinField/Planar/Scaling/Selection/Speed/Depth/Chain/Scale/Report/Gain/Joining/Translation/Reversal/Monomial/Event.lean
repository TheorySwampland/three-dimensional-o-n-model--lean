module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Private

/-! The marginal of the pinned word table is the expectation of two cylinder events under the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric Reference
open Reflect.Readout (Reads)
open Shield.Frontier.Letter.Activation.Record (forgetWord)
open Translation.Attach (sheet)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A] [Nonempty A]
    {X M : Finset Site} (T : Tilt A) {F : Test A} {δ K s : ℝ}
open MeasureTheory
open Shield.Frontier.Letter.Activation.Record (marginal)
variable [Fintype A] [MeasurableSingletonClass A] {Y : Finset Site}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem event_eq (w : ↥Y → A) (x : Site → A) :
    event Y w x = if Y.restrict x = w then 1 else 0 := by
  by_cases h : Y.restrict x = w <;> simp [event,MeasureTheory.cylinder,h]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem restrict_slot (hy : Y ⊆ T.zone) (x : Site → A) :
    forgetWord T Y (T.zone.restrict x) = Y.restrict x := by
  funext i
  change Translation.complete T.zone (T.zone.restrict x) i.val = x i.val
  rw [Translation.complete,dite_eq_left (hy i.property)]
  rfl

theorem marginal_event (hM : M ⊆ T.zone) (p : ↥M → A) (hy : Y ⊆ T.zone) (w : ↥Y → A) :
    Shield.Frontier.Letter.Activation.Record.marginal T (pin T M p) Y w =
      Reflect.Readout.expect T.base (event Y w * event M p) := by
  let H := fun x : ↥T.zone → A =>
    if forgetWord T Y x = w ∧ forgetWord T M x = p then (1:ℝ) else 0
  have hp : ∀ x, (event Y w * event M p) x = H (T.zone.restrict x) := by
    intro x
    rw [Pi.mul_apply,event_eq,event_eq]
    simp only [H,restrict_slot T hy,restrict_slot T hM]
    by_cases h : Y.restrict x = w <;> by_cases h' : M.restrict x = p <;> simp [h,h']
  rw [expect_word hp]
  change _ = ∑ x, entries T.base T.zone x * H x
  rw [Shield.Frontier.Letter.Activation.Record.marginal]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : forgetWord T Y x = w <;> by_cases h' : forgetWord T M x = p <;>
    simp [h,h',H,pin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
