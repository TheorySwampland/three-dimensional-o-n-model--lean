module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Tilt

/-! The two independently exposed readings feed the common pressure cancellation using the original microscopic tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Operation weightedRead)
open Translation.Reversal (evaluate)

variable {W : Finset Site → Type} [∀ X, MeasurableSpace (W X)] {θ : Wide}
    {U : Finset Site} {t : ℝ}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : ℕ → ℕ → ℕ → G →ₗ[ℝ] ℝ}
    {P : ℕ → ℕ → ℕ → ℕ → G} {R : ℕ → Operation G}
    {T : ∀ X, Reading (W X)} {x : ∀ X, ℕ → N (W X)}

open Translation (Tilt)
open Translation.Vacuum (average)
open Translation.Attach (sheet marked)

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    (Z : Tilt A) (f : Translation.Test A)
    {V : Finset Site → Type} [∀ X, MeasurableSpace (V X)] {η : Wide}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {J : ℕ → ℕ → ℕ → H →ₗ[ℝ] ℝ}
    {Q : ℕ → ℕ → ℕ → ℕ → H} {S : ℕ → Operation H}
    {B : ∀ X, Reading (V X)} {y : ∀ X, ℕ → N (V X)}

theorem input (h : ∀ i j, N.eval _ (x ∅ i) (T ∅ θ j) = if i = 0 ∧ j = 0 then 1 else 0)
    (hu : Expansion T θ x Z.zone R L P t (Translation.Vacuum.average Z (1 * sheet Z t Z.zone)))
    (hm : Expansion B η y Z.zone S J Q t (Translation.Vacuum.average Z (marked Z f * sheet Z t Z.zone))) :
    Translation.Reversal.Input Z f t (panel T θ x t) (panel B η y t) where
  empty := panel_empty _ h
  denominator := by
    rw [Translation.Vacuum.start,Translation.Vacuum.single_eq,← hu.apply,one_mul,sheet]
  numerator := hm.apply

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
