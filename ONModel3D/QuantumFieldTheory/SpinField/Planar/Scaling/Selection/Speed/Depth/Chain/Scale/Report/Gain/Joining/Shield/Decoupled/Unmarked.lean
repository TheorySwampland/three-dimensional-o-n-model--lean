module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Axis

/-! The empty-support reading is one on the whole disk if both the zero-order test and the unmarked activity are normalized. -/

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

theorem panel_empty (z : ℂ) (h : ∀ i j, N.eval _ (x ∅ i) (T ∅ θ j) =
    if i = 0 ∧ j = 0 then 1 else 0) :
    panel T θ x z ∅ = 1 := by
  simp only [panel,divided,card_empty,Nat.zero_add,continuation,h]
  rw [tsum_eq_single 0]
  · simp
    rw [tsum_eq_single 0]
    · simp
    intro i hi
    simp [hi]
  intro i hi
  simp [hi]

structure Expansion (T : ∀ X, Reading (W X)) (θ : Wide) (x : ∀ X, ℕ → N (W X))
    (U : Finset Site) (R : ℕ → Operation G) (L : ℕ → ℕ → ℕ → G →ₗ[ℝ] ℝ)
    (P : ℕ → ℕ → ℕ → ℕ → G) (t : ℝ) (y : ℂ) : Prop where
  paired : ∀ n, (R n).Paired n (L n)
  follows : ∀ n l, l ≤ n → Precision.Shuffle.follows n (R n) (P n l)
  summed : ∀ X ∈ U.powerset, HasSum (fun n => (collected (T X) θ (x X) t n : ℂ))
    ((t:ℂ)^X.card * panel T θ x t X)
  coefficient : ∀ n a, a ≤ n → (∑ X ∈ U.powerset, t^a*N.eval _ (x X a) (T X θ (n-a))) =
    weightedRead (L n) (P n) t a (n-a)
  source : HasSum (fun n => (L n 0 0 (P n n 0 0) : ℂ)) y

theorem Expansion.apply {y : ℂ} (h : Expansion T θ x U R L P t y) :
    y = Translation.Reversal.evaluate (t:ℂ) (panel T θ x t) U :=
  h.source.unique (real_read h.paired h.follows h.coefficient h.summed)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
