module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Event

/-! Summing over all pinned assignments gives the original local expectation, including when the tested set is empty. -/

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

theorem pin_mass (hM : M ⊆ T.zone) (p : ↥M → A) :
    (∑ x, pin T M p x) = entries T.base M p := by
  let f := fun x => if forgetWord T M x = p then (1:ℝ) else 0
  have h : ∀ x, event M p x = f (T.zone.restrict x) := by
    intro x
    rw [event_eq]
    simp only [f,restrict_slot T hM]
  rw [← event_mean,expect_word h]
  change _ = ∑ x, entries T.base T.zone x * f x
  exact sum_congr rfl fun x _ => by simp only [pin,f,mul_ite,mul_one,mul_zero]

theorem restore_mean (hf : Reads M F) :
    ∑ p, entries T.base M p * F (Translation.complete M p) =
      Reflect.Readout.expect T.base F :=
  (expect_word (V := M) (F := fun p => F (Translation.complete M p))
    (complete_eq hf.support) T.base).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
