module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Entry
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
/-! Continue the magnetic reading on a fixed disk. The cost of the outside observation is paid only once, even when the input is a product of many activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open UniqueCFT.Report (Law)
open Pairing (Two exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

open Metric

def continuation (T : Reading W) (θ : Wide) (x : N W) (z : ℂ) :=
  ∑' k, (N.eval W x (T θ k) : ℂ) * z ^ k

theorem continuation_real (T : Reading W) (θ : Wide) (x : N W) (t : ℝ) :
    continuation T θ x t = (series T θ x t : ℂ) := by
  simp only [continuation,series,Complex.ofReal_tsum,Complex.ofReal_mul,Complex.ofReal_pow]

theorem Decoupled.regular (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (x : N W) (hx : x ∈ grade D.used l)
    (hr : 0 < r) (hc : exp (2*charge B δ η θ*r) ≤ 3/2) :
    DifferentiableOn ℂ (continuation T θ x) (ball 0 r) ∧
    ∀ z ∈ ball (0:ℂ) r, ‖continuation T θ x z‖ ≤
      4*(2*(q.mean g)^(exponent F η c)*(δ⁻¹)^l*‖x‖)*exp (2*charge B δ η θ*r*n) := by
  let b := 2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖x‖
  let C := charge B δ η θ
  let U := fun k => b * exp (2*C*r*n) * (3/4)^k
  let u := fun (k : ℕ) (z : ℂ) => (N.eval W x (T θ k) : ℂ) * z ^ k
  have hp := q.mean_nonneg fun i => (hg i).1
  have hd := hq.positive
  have hb : 0 ≤ b := by unfold b; positivity
  have ha : 0 ≤ C := charge_nonneg D hd
  have hs : Summable U := ((hasSum_geometric_of_lt_one
    (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)).mul_left _).summable
  have hu (k : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) :
      ‖u k z‖ ≤ b * (coefficient C n k * r^k) := by
    rw [← mul_assoc]
    simp only [u,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
    exact mul_le_mul (h.estimate hq hg x hx hn k)
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le _) (by positivity)
      (by unfold coefficient; positivity)
  have he (k : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) : ‖u k z‖ ≤ U k := by
    unfold U
    rw [mul_assoc b]
    exact (hu k z hz).trans (mul_le_mul_of_nonneg_left (coefficient_bound ha hr.le hc _ _) hb)
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hs (F := u)
    (fun k => (by unfold u; fun_prop : Differentiable ℂ (u k)).differentiableOn)
    isOpen_ball he,fun z hz => ?_⟩
  exact series_price ha hb hr.le hc
    (Summable.of_norm_bounded hs (fun k => he k z hz)).hasSum (fun k => hu k z hz)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
