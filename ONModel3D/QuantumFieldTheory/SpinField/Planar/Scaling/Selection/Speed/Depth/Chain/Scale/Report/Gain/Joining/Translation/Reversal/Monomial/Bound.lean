module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Error

/-! The sum of responses for the unaffected positions needs only a uniform bound on its basis and unit prices on the physical disk. -/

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

theorem estimate [Nonempty A] (hd : T.Disk δ K) (hx : X.card ≤ k)
    (hξ : ξ ∈ ball (0:ℂ) δ) (hu : ‖ξ‖ ≤ 1) (hc : 0 ≤ C)
    (hL : ∀ Y ⊆ X, ∀ w, ‖L Y w ξ‖ ≤ C) :
    ‖evaluate T U X L ξ‖ ≤ number A k * C := by
  refine total hx _ hc fun Y hY w => ?_
  rw [norm_mul,norm_mul,norm_pow,priceWord,norm_prod]
  refine (mul_le_of_le_one_left (by positivity)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => letter_small hd hξ _ _))).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hu)).trans (hL Y hY w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
