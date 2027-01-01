module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Complex
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Use the complexified real pairing on arbitrary exterior graph measures and pay two per complex slot. -/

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

open Acceleration.Scalar (Hull embed)
open Translation.Reversal (extend extend_real extend_norm)

include h hq hg hn hc hx hC hp hd

theorem Decoupled.outer (hρ : 2*(δ⁻¹*C) ≤ ρ)
    (ho : m = 0 → ∀ j, A (j+1) = 0) :
    ∃ L : ContinuousMultilinearMap ℂ (fun i => Hull (E i)) ℂ,
      (∀ y : ∀ i, E i, L (fun i => embed _ (y i)) =
        Record.divided T θ (fun j => A j y) m t) ∧
      ∀ x, ‖L x‖ ≤ (gross θ (q.mean g) (exponent F η c) (charge B δ η θ) t n / 4 *
        ρ^m) * ∏ i, (2*‖x i‖) := by
  obtain ⟨L,hL,he⟩ := h.functional hq hg hn hc hx hC hp hd hρ ho
  refine ⟨extend L,fun y => (extend_real L y).trans (he y),fun x => ?_⟩
  have hp' := (extend_norm L).trans (mul_le_mul_of_nonneg_left hL (by positivity))
  exact ((extend L).le_opNorm x).trans
    ((mul_le_mul_of_nonneg_right hp' (by positivity)).trans_eq
      (by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]; ring))

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
