module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Multilinear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
/-! Bound the real marked functional by the initial register price. External activities enter only through their own norms. -/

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

open Physical.TreeLaw (gross)

variable {C ρ : ℝ} {m p : ℕ} {E : Fin p → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {A : ℕ → ContinuousMultilinearMap ℝ E (N W)}
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hx : ∀ j y, A j y ∈ grade D.used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖A j‖ ≤ exp θ.val*C^j)
    (hd : δ⁻¹*C*|t| ≤ 1/2)

include h hq hg hn hc hx hC hp hd

theorem Decoupled.functional (hρ : 2*(δ⁻¹*C) ≤ ρ)
    (ho : m = 0 → ∀ j, A (j+1) = 0) :
    ∃ L : ContinuousMultilinearMap ℝ E ℝ,
      ‖L‖ ≤ gross θ (q.mean g) (exponent F η c) (charge B δ η θ) t n / 4 * ρ^m ∧
      ∀ y, (L y : ℂ) = Record.divided T θ (fun j => A j y) m t := by
  let M := gross θ (q.mean g) (exponent F η c) (charge B δ η θ) t n / 4 * ρ^m
  let f := multilinear T θ A t m (h.values_sum hq hg hn hc hx hC hp hd m)
  have hm : 0 ≤ M := mul_nonneg (div_nonneg (Physical.TreeLaw.gross_nonneg
    (q.mean_nonneg fun x => (hg x).1)) (by norm_num))
    (pow_nonneg (le_trans (by have := hq.positive; positivity) hρ) _)
  have he (y : ∀ i, E i) : (f y : ℂ) = Record.divided T θ (fun j => A j y) m t :=
    h.values_eq hq hg hn hc hx hC hp hd m y
  have hb (y : ∀ i, E i) (hy : ∀ i, ‖y i‖ ≤ 1) : ‖f y‖ ≤ M := by
    rw [← Complex.norm_real,he]
    refine h.divided_price hq hg hn hc (fun j => hx j y) hC (fun j => ?_) hρ hd ?_
    · exact ((A j).le_opNorm y).trans ((mul_le_of_le_one_right
        (norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hy i))).trans (hp j))
    intro h₀ j
    rw [ho h₀ j]
    rfl
  exact ⟨f.mkContinuous M (unit_estimate hb),
    ContinuousMultilinearMap.opNorm_le_bound hm (unit_estimate hb),he⟩

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
