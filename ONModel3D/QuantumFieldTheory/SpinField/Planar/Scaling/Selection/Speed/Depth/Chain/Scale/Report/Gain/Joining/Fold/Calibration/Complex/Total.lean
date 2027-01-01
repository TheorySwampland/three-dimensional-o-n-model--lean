module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Moving
import Mathlib.Tactic.Positivity

/-! Sum the marked exterior series normally on the common price disk, keeping the pointwise price on the final bound. -/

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

open Physical.TreeLaw (gross gross_nonneg)


variable (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hr : 0 < r) (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
include h hq hg hn hr hc

theorem Decoupled.moving (hx : ∀ j y, A j y ∈ grade D.used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖A j‖ ≤ exp θ.val*C^j)
    (hd : δ⁻¹*C*r ≤ 1/2) (m : ℕ)
    (hv : ∀ z ∈ ball (0:ℂ) r, AnalyticAt ℂ v z)
    {M : ℝ} (hM : 0 ≤ M) (hprice : ∀ z ∈ ball (0:ℂ) r, slotPrice (v z) ≤ M) :
    DifferentiableOn ℂ (Record.moving T θ A m v) (ball 0 r) ∧
    ∀ z ∈ ball (0:ℂ) r,
      ‖Record.moving T θ A m v z‖ ≤
        2*(gross θ (q.mean g) (exponent F η c) (charge B δ η θ) r n / 4 *
          (δ⁻¹*C)^m * slotPrice (v z)) := by
  let b := gross θ (q.mean g) (exponent F η c) (charge B δ η θ) r n / 4 * (δ⁻¹*C)^m
  have ha := q.mean_nonneg fun i => (hg i).1
  have hδ := hq.positive
  have hb : 0 ≤ b := by unfold b gross; positivity
  let f := fun (j : ℕ) (z : ℂ) => Record.probe T θ (A (m+j)) (v z) z * z^j
  have ht (z) (hz : z ∈ ball (0:ℂ) r) := h.moving_bound hq hg hn hr hc hx hC hp hd m hv hM hprice hz
  have he (j : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) :
      ‖f j z‖ ≤ b*M*(1/2)^j :=
    (ht z hz j).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hprice z hz) hb)
      (by positivity))
  have hh (j : ℕ) : DifferentiableOn ℂ (f j) (ball 0 r) :=
    (h.probe hq hg hn hr hc (hx (m+j)) hv hM hprice).1.mul (differentiableOn_id.pow _)
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm
    (hasSum_geometric_two.mul_left (b*M)).summable (F := f) hh isOpen_ball he,?_⟩
  intro z hz
  exact (tsum_of_norm_bounded (hasSum_geometric_two.mul_left (b*slotPrice (v z)))
    (fun j => ht z hz j)).trans_eq (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
