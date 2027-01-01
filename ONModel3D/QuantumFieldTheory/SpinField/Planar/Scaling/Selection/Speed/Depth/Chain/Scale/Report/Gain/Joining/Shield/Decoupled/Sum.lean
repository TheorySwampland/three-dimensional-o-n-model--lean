module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Entry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum each graded terminal and the empty source. The same private
floor pays only for the labels used on this term. -/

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

variable (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp r ≤ 3/2) (hr : 2*charge B δ η θ*|t| ≤ r)

include h hq hg hn hc hr

theorem Decoupled.sum (x : N W) (hx : x ∈ grade D.used l) :
    HasSum (fun k => N.eval W x (T θ k) * t^k) (series T θ x t) ∧
    |series T θ x t| ≤
      4*(2*(q.mean g)^(exponent F η c)*(δ⁻¹)^l*‖x‖)*exp (2*charge B δ η θ*|t| *n) := by
  let b := 2 * (q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖x‖
  have hp := q.mean_nonneg fun i => (hg i).1
  have hd := hq.positive
  have hb : 0 ≤ b := by unfold b; positivity
  have ha := charge_nonneg D hd
  have he := (Real.exp_le_exp.mpr hr).trans hc
  have ht (j : ℕ) : ‖N.eval W x (T θ j) * t^j‖ ≤ b * exp (2*charge B δ η θ*|t| *n) * (3/4)^j := by
    rw [Real.norm_eq_abs,abs_mul,abs_pow,mul_assoc b]
    exact (mul_le_mul_of_nonneg_right (h.estimate hq hg x hx hn j) (pow_nonneg (abs_nonneg t) j)).trans
      ((mul_assoc b _ _).trans_le (mul_le_mul_of_nonneg_left
        (coefficient_bound ha (abs_nonneg t) he n j) hb))
  have hs := (Summable.of_norm_bounded (g := fun j => b * exp (2*charge B δ η θ*|t| *n) * (3/4)^j)
    (((hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)).mul_left (b * exp (2*charge B δ η θ*|t| *n))).summable)
    ht).hasSum
  exact ⟨hs,Activation.paid ha hb he hs (h.estimate hq hg x hx hn)⟩

theorem Decoupled.change {w : W} (hw : D.used w = 0) (he : D.graph w = empty) :
    |series T θ (vacuum θ w) t - q.mean g| ≤
      Initial.variation (ceiling θ) r n * (q.mean g)^(exponent F η c) := by
  let P := (q.mean g)^(exponent F η c)
  have hp : 0 ≤ P := Real.rpow_nonneg (q.mean_nonneg fun i => (hg i).1) _
  have hd := charge_nonneg D hq.positive
  have ht (k : ℕ) : |N.eval W (vacuum θ w) (T θ k)| ≤
      2 * P * exp θ.val * coefficient (charge B δ η θ) n k := by
    have hh := h.estimate hq hg _ (vacuum_mem hw) hn k
    rw [pow_zero,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (vacuum_bound θ w) (by positivity)) (by unfold coefficient; positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (error_le hd hr) hp)
  conv_lhs => rw [← h.origin hq hw he]
  exact (variation hd (b := 2 * P * exp θ.val) (by positivity) ((Real.exp_le_exp.mpr hr).trans hc)
    (h.sum hq hg hn hc hr _ (vacuum_mem hw)).1 ht).trans_eq (by unfold error P; ring)

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
