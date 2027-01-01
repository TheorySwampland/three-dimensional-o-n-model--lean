module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform convergence of the complexified reading with a moving tuple of marked exterior inputs. -/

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

variable (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hr : 0 < r) (hc : exp (2*charge B δ η θ*r) ≤ 3/2)
include h hq hg hn hr hc

theorem Decoupled.probe (hx : ∀ y, V y ∈ grade D.used l)
    (hv : ∀ z ∈ ball (0:ℂ) r, AnalyticAt ℂ v z)
    {M : ℝ} (hM : 0 ≤ M) (hprice : ∀ z ∈ ball (0:ℂ) r, slotPrice (v z) ≤ M) :
    DifferentiableOn ℂ (fun z => Record.probe T θ V (v z) z) (ball 0 r) ∧
    ∀ z ∈ ball (0:ℂ) r,
      ‖Record.probe T θ V (v z) z‖ ≤
        4*(2*(q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖V‖ * slotPrice (v z)) *
          exp (2*charge B δ η θ*r*n) := by
  let b := 2*(q.mean g)^(exponent F η c) * (δ⁻¹)^l * ‖V‖
  let C := charge B δ η θ
  let U := fun k => b*M*exp (2*C*r*n)*(3/4)^k
  let f := fun (k : ℕ) (z : ℂ) => extend (entry T θ V k) (v z) * z^k
  have hp := q.mean_nonneg fun i => (hg i).1
  have hd := hq.positive
  have hb : 0 ≤ b := by unfold b; positivity
  have ha : 0 ≤ C := charge_nonneg D hd
  have hs : Summable U := ((hasSum_geometric_of_lt_one
    (by norm_num : 0 ≤ (3/4:ℝ)) (by norm_num)).mul_left _).summable
  have hf (k : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) : ‖f k z‖ ≤ U k := by
    unfold U
    rw [mul_assoc (b*M)]
    refine (h.slot hq hg hn hx (v z) hz k).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hprice z hz) hb)
      (coefficient_bound ha hr.le hc n k) (by change 0 ≤ coefficient C n k * r^k; unfold coefficient; positivity) (by positivity)
  have hh (k : ℕ) : DifferentiableOn ℂ (f k) (ball 0 r) := by
    refine DifferentiableOn.mul ?_ (differentiableOn_id.pow _)
    exact fun z hz => ((extend (entry T θ V k)).analyticAt.comp
      (hv z hz)).differentiableAt.differentiableWithinAt
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hs (F := f) hh isOpen_ball hf,
    fun z hz => ?_⟩
  exact series_price ha (mul_nonneg hb (slotPrice_nonneg _)) hr.le hc
    (Summable.of_norm_bounded hs (fun k => hf k z hz)).hasSum (h.slot hq hg hn hx (v z) hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
