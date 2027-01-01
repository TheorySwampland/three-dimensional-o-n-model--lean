module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Growth
import Mathlib.Tactic.Ring

/-! Transfer a discrepancy on the physical circle to all Taylor orders up to the common support budget. -/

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

def coefficientCost (A : Type) [Fintype A] (k : ℕ) (C r : ℝ) :=
  number A k * k * C / r^k

theorem compare [Nonempty A] {r : ℝ} (hd : T.Disk δ K) (hd' : T'.Disk δ K)
    (hx : X.card ≤ k) (hr : 0 < r) (hr' : r ≤ 1) (hs : r < s) (hs' : s ≤ δ)
    (hc : 0 ≤ C) (hL : ∀ Y ⊆ X, ∀ w, AnalyticOnNhd ℂ (L Y w) (ball 0 s) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖L Y w z‖ ≤ C)
    (hε : 0 ≤ ε) (he : ∀ z ∈ sphere (0:ℂ) r, ∀ x ∈ X, ∀ w,
      ‖T.u x w z - T'.u x w z‖ ≤ ε) (hi : i ≤ k) :
    ‖coeff (evaluate T U X L) i - coeff (evaluate T' U X L) i‖ ≤
      coefficientCost A k C r * ε := by
  have h₁ : AnalyticOnNhd ℂ (evaluate T U X L) (ball 0 s) :=
    fun z hz => analytic hd (ball_subset_ball hs' hz) (fun Y hY w => (hL Y hY w).1 _ hz)
  have h₂ : AnalyticOnNhd ℂ (evaluate T' U X L) (ball 0 s) :=
    fun z hz => analytic hd' (ball_subset_ball hs' hz) (fun Y hY w => (hL Y hY w).1 _ hz)
  have hz : (0:ℂ) ∈ ball 0 s := mem_ball_self (hr.trans hs)
  rw [← coeff_sub (h₁ 0 hz) (h₂ 0 hz)]
  refine (coefficient_norm (h₁.sub h₂) hr hs
    (B := number A k * (k * ε * C)) ?_ i).trans ?_
  · intro z hz
    have hnorm : ‖z‖ = r := by simpa only [mem_sphere,dist_zero_right] using hz
    have h := sphere_subset_ball hs hz
    exact error hd hd' hx (ball_subset_ball hs' h) (hnorm.trans_le hr') hc
      (fun Y hY w => (hL Y hY w).2 z h) hε (he z hz)
  have hpos : 0 ≤ number A k := by unfold number; positivity
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos hr _)
    (pow_le_pow_of_le_one hr.le hr' hi)).trans_eq ?_
  unfold coefficientCost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
