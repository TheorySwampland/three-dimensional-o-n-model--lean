module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Use a common radius for the empty term and every normalized
terminal. The denominator is never absorbed into the constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}

variable {D : Record F W η θ B X} {T : Record.Reading W} {δ b : ℝ}

namespace Record

open UniqueCFT.Report (Law)
open Pairing (Realized exponent)
open Acceleration.Support (Fiber Carrier)
open Real (exp)

variable {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)

variable {r : ℝ}

def ceiling (θ : Wide) := 8 * exp θ.val

theorem paid (h : D.Test T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (x : N W) (hx : x ∈ grade D.used l)
    (hn : X.card ≤ n) (hc : exp r ≤ 3/2) (hr : 2*charge B δ η θ*|t| ≤ r)
    (hu : (δ⁻¹)^l * ‖x‖ ≤ exp θ.val) {z : ℝ}
    (hs : HasSum (fun k => N.eval W x (T θ k) * t^k) z) :
    |z| ≤ Initial.cap (ceiling θ) r n * (q.mean g)^(exponent F η c) := by
  have hd := hq.positive
  have ht := charge_nonneg D hd
  refine (h.terminal hq hg x hx hn ((Real.exp_le_exp.mpr hr).trans hc) hs).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (q.mean_nonneg fun i => (hg i).1) _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
    (Real.exp_le_exp.mpr (mul_le_mul hr (le_add_of_nonneg_right zero_le_one)
      (Nat.cast_nonneg _) (le_trans (by positivity) hr))) (Real.exp_pos _).le (by unfold ceiling; positivity)

theorem error_le (hd : 0 ≤ b) (hr : 2*b*|t| ≤ r) :
    error θ b t n ≤ Initial.variation (ceiling θ) r n := by
  have ht : b * |t| ≤ r := (by
    rw [mul_assoc] at hr
    exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)).trans hr)
  unfold error Initial.variation ceiling
  rw [Nat.cast_add,Nat.cast_one]
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hr (by positivity))) (Real.exp_pos _).le ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity))
    ring
  have : 0 ≤ r := (by positivity : 0 ≤ b * |t|).trans ht
  positivity

theorem empty_difference (hq : Base μ Q q δ) {p : Law (I → Z)}
    {w : W} (hw : D.used w = 0) (he : D.graph w = empty)
    (hn : X.card ≤ n) (hc : exp r ≤ 3/2) (hr : 2*charge B δ η θ*|t| ≤ r)
    (hs : ∀ g : (I → Z) → ℝ, (∀ i, g i ∈ Set.Icc 0 1) →
      ∃ T : Reading W, D.Test T c μ Q g ∧
      HasSum (fun k => N.eval W (vacuum θ w) (T θ k) * t^k) (p.mean g)) :
    Difference p q (Initial.variation (ceiling θ) r n) (exponent F η c) := by
  intro g hg
  refine (difference hq hw he hn ((Real.exp_le_exp.mpr hr).trans hc) hs g hg).trans ?_
  exact mul_le_mul_of_nonneg_right (error_le (charge_nonneg D hq.positive) hr)
    (Real.rpow_nonneg (q.mean_nonneg fun i => (hg i).1) _)

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
