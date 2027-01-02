module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Budget
import Mathlib.Tactic.Positivity

/-! The same bounded cost controls every point of the analytic tuple without shrinking the individual slot radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset Filter Metric
open Translation.Reversal (feeAt)
open Network Network.Flow MeasureTheory
open Frontier.Letter
open Frontier.Letter.Activation (Record grade)
open Frontier.Letter.Activation.Record (charge divided attach attach_bound attach_grade slotPrice)
open Acceleration.Support (tensor)
open Acceleration.Scalar (Hull embed)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Frontier.Letter.Physical.TreeLaw (gross gross_nonneg)
open Pairing (exponent)
open UniqueCFT.Report (Law)
open Real (exp)
open scoped Classical Topology

variable {δ C K H s : ℝ} {W X : Finset Site} {L : Finset SlotIndex} {z : ℂ}
    {κ W₀ U₀ : Type} [MeasurableSpace W₀] [MeasurableSpace U₀] {F₀ : Frame κ}
    {η θ : Wide} {n : ℕ} {k₀ : ℝ}
    {D₁ : Activation.Record F₀ W₀ η θ k₀ X} {T₀ : Activation.Record.Reading W₀}
    {Ω I Z₀ : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z₀] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z₀}
    {q : Law (I → Z₀)} {c : ℝ} {g : (I → Z₀) → ℝ}
    {used : U₀ → ℕ} {x : ℕ → N U₀} {K₀ ρ : ℝ}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {E : Fin L.card → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)]

theorem Complete.envelope (h : Complete H L)
    (_hs : 0 < s) (e : Fin L.card ≃ ↥L) (v : ∀ i, Hull (E i)) (hz : z ∈ ball (0:ℂ) s)
    (hv : ∀ i, (2:ℝ)^((e i).val.1+(e i).val.2.card) * ‖v i‖ ≤
      ‖Translation.Packet.weight (feeAt C K (e i).val.1) z (e i).val.2‖) :
    slotPrice v ≤ s^degree L * payment C K L := by
  have h₁ : L.card ≤ volume L := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h.twice_card
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h₁)
    (prod_nonneg (s := univ) fun i _ => norm_nonneg (v i))).trans ?_
  refine (cost e v hv).trans (mul_le_mul_of_nonneg_right ?_ (by unfold payment; positivity))
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz).le _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
