module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Divide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Complex
import Mathlib.Tactic.Positivity

/-! Complexify each coefficient of the signed reading before summing in the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory Filter Metric
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Pairing (exponent)
open Real (exp)
open Acceleration.Scalar (Hull embed)
open Translation.Reversal (extend extend_norm extend_real)
open scoped Classical Topology

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {k l n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ r : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}
    {C ρ : ℝ} {m p : ℕ} {E : Fin p → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {A : ℕ → ContinuousMultilinearMap ℝ E (N W)}
    {V : ContinuousMultilinearMap ℝ E (N W)}
    {v : ℂ → ∀ i, Hull (E i)} {z : ℂ}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def entry (T : Reading W) (θ : Wide) (V : ContinuousMultilinearMap ℝ E (N W)) (k : ℕ) :=
  ((N.eval W).flip (T θ k)).compContinuousMultilinearMap V

def probe (T : Reading W) (θ : Wide) (V : ContinuousMultilinearMap ℝ E (N W))
    (v : ∀ i, Hull (E i)) (z : ℂ) :=
  ∑' k, extend (entry T θ V k) v * z^k

theorem probe_real (T : Reading W) (θ : Wide) (V : ContinuousMultilinearMap ℝ E (N W))
    (v : ∀ i, E i) (z : ℂ) :
    probe T θ V (fun i => embed _ (v i)) z = continuation T θ (V v) z := by
  unfold probe continuation
  refine tsum_congr fun k => ?_
  rw [extend_real]
  rfl

theorem Decoupled.entry_bound (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hx : ∀ y, V y ∈ grade D.used l) (k : ℕ) :
    ‖entry T θ V k‖ ≤
      2*(q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖V‖ * coefficient (charge B δ η θ) n k := by
  have ha := q.mean_nonneg fun i => (hg i).1
  have hd := hq.positive
  have hh := charge_nonneg D hd
  apply ContinuousMultilinearMap.opNorm_le_bound (by unfold coefficient; positivity)
  intro y
  rw [Real.norm_eq_abs]
  apply (h.estimate hq hg (V y) (hx y) hn k).trans
  rw [mul_right_comm _ (coefficient ..) (∏ i, ‖y i‖),mul_assoc _ ‖V‖]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (V.le_opNorm y) (by positivity)) (by unfold coefficient; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
