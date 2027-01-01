module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Evaluate
import Mathlib.Tactic.Ring

/-! Restoring all powers forces the degree to be at least the size of the activated support, including for the normalized marked series. -/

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

theorem growth [Nonempty A] (hd : T.Disk δ K) (hξ : ξ ∈ ball (0:ℂ) δ)
    (hc : 0 ≤ C) (hL : ∀ Y ⊆ X, ∀ w, ‖L Y w ξ‖ ≤ C) :
    ‖evaluate T U X L ξ‖ ≤ number A X.card * ((max 1 K)^X.card*C) * ‖ξ‖^X.card := by
  rw [mul_assoc (number A X.card)]
  refine total (U := U) le_rfl _ (by positivity) fun Y hY w => ?_
  rw [norm_mul,norm_mul,norm_pow]
  have hk := hd.price
  have h₁ : K^Y.card ≤ (max 1 K)^X.card :=
    (pow_le_pow_left₀ hk (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (card_le_card hY))
  refine (mul_le_mul (priceWord_bound T hd w hξ)
    (mul_le_mul_of_nonneg_left (hL Y hY w) (by positivity)) (by positivity)
    (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hc)
    (pow_nonneg (norm_nonneg ξ) X.card)
  refine le_trans (le_of_eq ?_) he
  rw [mul_pow,show ‖ξ‖^X.card = ‖ξ‖^Y.card * ‖ξ‖^(X.card-Y.card) by
    rw [← pow_add,Nat.add_sub_of_le (card_le_card hY)]]
  ring

theorem order [Nonempty A] (hd : T.Disk δ K) (hs : 0 < s) (hs' : s ≤ δ)
    (hc : 0 ≤ C) (hL : ∀ Y ⊆ X, ∀ w, AnalyticOnNhd ℂ (L Y w) (ball 0 s) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖L Y w z‖ ≤ C)
    (hi : i < X.card) : coeff (evaluate T U X L) i = 0 :=
  coefficient_zero hs (fun _ hz => analytic hd (ball_subset_ball hs' hz)
    (fun Y hY w => (hL Y hY w).1 _ hz)) (fun _ hz =>
      growth hd (ball_subset_ball hs' hz) hc (fun Y hY w => (hL Y hY w).2 _ hz)) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
