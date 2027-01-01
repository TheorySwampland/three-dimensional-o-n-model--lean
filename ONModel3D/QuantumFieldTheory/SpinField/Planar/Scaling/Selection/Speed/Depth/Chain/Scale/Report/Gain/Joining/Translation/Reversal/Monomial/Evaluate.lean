module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Estimate
import Mathlib.Tactic.Positivity

/-! Keep the variable microscopic prices outside the response to each assignment. All unassigned powers are restored at the activated support. -/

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

def evaluate (T : Tilt A) (U X : Finset Site)
    (L : ∀ Y : Finset Site, (↥Y → A) → ℂ → ℂ) (ξ : ℂ) :=
  ∑ Y ∈ (U ∩ X).powerset, ∑ w, priceWord T Y w ξ * (ξ^(X.card-Y.card) * L Y w ξ)

theorem analytic (hd : T.Disk δ K) (hξ : ξ ∈ ball (0:ℂ) δ)
    (hL : ∀ Y ⊆ X, ∀ w, AnalyticAt ℂ (L Y w) ξ) :
    AnalyticAt ℂ (evaluate T U X L) ξ := by
  refine analyticAt_fun_sum _ fun Y hY => analyticAt_fun_sum _ fun w _ => ?_
  exact (priceWord_analytic T hd w hξ).mul ((analyticAt_id.pow _).mul
    (hL Y ((mem_powerset.mp hY).trans inter_subset_right) w))

def number (A : Type) [Fintype A] (k : ℕ) : ℝ := 2^k * (Fintype.card A:ℝ)^k

omit [MeasurableSpace A] in
theorem total [Nonempty A] (hx : X.card ≤ k)
    (f : ∀ Y : Finset Site, (↥Y → A) → ℂ) (hc : 0 ≤ C)
    (h : ∀ Y ⊆ X, ∀ w, ‖f Y w‖ ≤ C) :
    ‖∑ Y ∈ (U ∩ X).powerset, ∑ w, f Y w‖ ≤ number A k * C := by
  rw [number,mul_assoc]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ((Fintype.card A:ℝ)^k*C)
    (fun Y hY => ?_)).trans ?_)
  · have hy : Y ⊆ X := (mem_powerset.mp hY).trans inter_subset_right
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C
      (fun w _ => h Y hy w)).trans ?_)
    rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast Fintype.card_pos (α := A))
        ((card_le_card hy).trans hx)) hc
  rw [nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
    ((card_le_card inter_subset_right).trans hx)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
