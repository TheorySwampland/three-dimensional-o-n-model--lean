module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Evaluate

/-! On the unit disk the unassigned powers never increase a difference. The error is uniform over all finite supports of the chosen cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric
open Shield.Frontier.Letter.Activation.Record (priceWord)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A]
    {X Y U : Finset Site} {T T' : Tilt A}
    {δ K s C ε : ℝ} {ξ : ℂ} {k i : ℕ}
open Shield.Frontier.Letter.Activation.Record (priceWord_analytic priceWord_bound)
variable [Fintype A]
    {L : ∀ Y : Finset Site, (↥Y → A) → ℂ → ℂ}

theorem error [Nonempty A] (hd : T.Disk δ K) (hd' : T'.Disk δ K)
    (hx : X.card ≤ k) (hξ : ξ ∈ ball (0:ℂ) δ) (hu : ‖ξ‖ ≤ 1) (hc : 0 ≤ C)
    (hL : ∀ Y ⊆ X, ∀ w, ‖L Y w ξ‖ ≤ C)
    (hε : 0 ≤ ε) (he : ∀ i ∈ X, ∀ w, ‖T.u i w ξ - T'.u i w ξ‖ ≤ ε) :
    ‖evaluate T U X L ξ - evaluate T' U X L ξ‖ ≤ number A k * (k * ε * C) := by
  simp only [evaluate,← sum_sub_distrib,← sub_mul]
  refine total hx _ (by positivity) fun Y hY w => ?_
  rw [norm_mul,norm_mul,norm_pow]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact (word_error hd hd' hξ w (fun _ hi => he _ (hY hi))).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hY).trans hx)) hε)
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans
    (hL Y hY w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
