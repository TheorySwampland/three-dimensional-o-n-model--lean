module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Budget
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The tested terminal reading converges absolutely throughout the
common disk. The empty history in a signed expansion can therefore
use this same series directly. -/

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

variable {r : ℝ}

def series (T : Reading W) (θ : Wide) (x : N W) (t : ℝ) :=
  ∑' k, N.eval W x (T θ k) * t^k

theorem Test.hasSum (h : D.Test T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (x : N W) (hx : x ∈ grade D.used l)
    (hc : exp r ≤ 3/2) (hr : 2*charge B δ η θ*|t| ≤ r) :
    HasSum (fun k => N.eval W x (T θ k) * t^k) (series T θ x t) := by
  let b := 2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖x‖
  have hp := q.mean_nonneg fun i => (hg i).1
  have hd := hq.positive
  have hb : 0 ≤ b := by unfold b; positivity
  have hh := hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)
  apply Summable.hasSum
  apply Summable.of_norm_bounded (g := fun j => b * exp (2*charge B δ η θ*|t| * X.card) * (3/4)^j)
    (hh.mul_left _).summable
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_pow,mul_assoc b]
  refine (mul_le_mul_of_nonneg_right (h.estimate hq hg x hx le_rfl j)
    (pow_nonneg (abs_nonneg t) j)).trans ?_
  change b * coefficient _ _ _ * _ ≤ _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (coefficient_bound (charge_nonneg D hd) (abs_nonneg t)
      ((Real.exp_le_exp.mpr hr).trans hc) X.card j) hb

theorem Test.summed (h : D.Test T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (x : N W) (hx : x ∈ grade D.used l)
    (hn : X.card ≤ n) (hc : exp r ≤ 3/2) (hr : 2*charge B δ η θ*|t| ≤ r)
    (hu : (δ⁻¹)^l * ‖x‖ ≤ exp θ.val) :
    |series T θ x t| ≤ Initial.cap (ceiling θ) r n * (q.mean g)^(exponent F η c) :=
  paid h hq hg x hx hn hc hr hu (h.hasSum hq hg x hx hc hr)

end Record

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
