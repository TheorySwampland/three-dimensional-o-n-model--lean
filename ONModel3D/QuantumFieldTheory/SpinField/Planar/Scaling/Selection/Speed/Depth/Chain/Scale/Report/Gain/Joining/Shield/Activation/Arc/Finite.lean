module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Summation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Variation
import Mathlib.Tactic.Positivity

/-! Bound the stripped observation on any fixed support. The size of a larger diagram from which it was transferred is absent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory Metric
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l m n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c : ℝ} {g : (I → Z) → ℝ}
    {H M : ℝ} {x : ℕ → N W} {z : ℂ}

def price_on (δ H M : ℝ) (k n : ℕ) :=
  2*(4*(2*1*M)*(max 1 (δ⁻¹*H))^k*(3/2:ℝ)^n)

theorem Decoupled.paid_on (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hr : 0 < r)
    (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
    (hx : ∀ j, x j ∈ grade D.used j)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hp : ∀ j, ‖x j‖ ≤ M*H^j)
    (hd : δ⁻¹*H*r ≤ 1/2) (hn : X.card ≤ n) (hm : m ≤ k) :
    AnalyticOnNhd ℂ (Record.divided T θ x m) (ball (0:ℂ) r) ∧
      ∀ z ∈ ball (0:ℂ) r, ‖Record.divided T θ x m z‖ ≤ price_on δ H M k n := by
  have hx' (j) : x j ∈ grade D.used (0+j) := by rw [Nat.zero_add]; exact hx j
  have hs := h.divided hq hg hn hr hc x m hx' hH hM hp hd
  refine ⟨hs.1.analyticOnNhd isOpen_ball,fun z hz => ((hs.2 z hz).2).trans ?_⟩
  have hδ := hq.positive
  have h₀ := q.mean_nonneg fun i => (hg i).1
  have h₁ : (q.mean g)^(exponent F η c) ≤ 1 :=
    (Real.rpow_le_rpow h₀ (q.mean_le fun i => (hg i).2)
      (exponent_range F h.width h.positive).1.le).trans_eq (Real.one_rpow _)
  have h₂ : (δ⁻¹*H)^m ≤ (max 1 (δ⁻¹*H))^k :=
    (pow_le_pow_left₀ (by positivity) (le_max_right ..) _).trans
      (pow_le_pow_right₀ (le_max_left ..) hm)
  have h₃ : exp (2*charge B δ η θ*r*n) ≤ (3/2:ℝ)^n := by
    rw [Real.exp_mul_natCast]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hc _
  rw [pow_zero,mul_one,price_on]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mul_le_mul
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h₁ zero_le_two) hM) (by positivity))
      h₂ (by positivity) (by positivity)) h₃ (by positivity) (by positivity)) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
