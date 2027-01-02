module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Tensor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Charge the marked support and the whole tuple of complex slots against their physical fee. -/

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

variable {a χ b : ℝ} {d : ℕ}

theorem Complete.estimate (h : Complete H L) (ha : 0 ≤ a)
    (hr : exp (4*b*|s| * d) ≤ 2) :
    gross θ a χ b s (n + d*(W.card + volume L)) * (2:ℝ)^L.card ≤
      gross θ a χ b s n * (2:ℝ)^W.card * 2^volume L := by
  have ht : exp (2*(2*b*|s| * d)) ≤ 2 := by
    rw [show 2*(2*b*|s| * d) = 4*b*|s| * d by ring]
    exact hr
  rw [gross,gross,Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc (2*b*|s|),
    Real.exp_add,mul_comm (2*b*|s| * d),Real.exp_natCast_mul]
  have hm := h.pays (m := W.card) ht
  refine (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ 4*8*a^χ * exp θ.val * exp (2*b*|s| * n))).trans_eq ?_))
  · ring
  ring

variable {E : Fin L.card → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)]

theorem Complete.budget (h : Complete H L) (ha : 0 ≤ a)
    (hr : exp (4*b*|s| * d) ≤ 2) (hC : 0 ≤ K₀) (hδ : 0 < δ)
    (hρ : 2*(δ⁻¹*K₀) ≤ ρ) (e : Fin L.card ≃ ↥L) (v : ∀ i, Hull (E i))
    (hv : ∀ i, (2:ℝ)^((e i).val.1+(e i).val.2.card) * ‖v i‖ ≤
      ‖Translation.Packet.weight (feeAt C K (e i).val.1) z (e i).val.2‖) :
    2*(gross θ a χ b s (n+d*(W.card+volume L)) / 4 *
        (δ⁻¹*K₀)^W.card * slotPrice v) ≤
      (2*gross θ a χ b s n/4 * ρ^W.card) * (‖z‖^degree L * payment C K L) := by
  have hρ₀ := (show 0 ≤ 2*(δ⁻¹*K₀) by positivity).trans hρ
  have hg := gross_nonneg (θ := θ) (χ := χ) (b := b) (t := s) (n := n) ha
  have hs := cost e v hv
  have h₁ := mul_le_mul_of_nonneg_right (h.estimate (χ := χ) (θ := θ) (n := n) (W := W) ha hr)
    (show 0 ≤ (δ⁻¹*K₀)^W.card * ∏ i, ‖v i‖ by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2/4)).trans ?_)
  · unfold slotPrice
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ W.card)
      (by positivity : 0 ≤ 2*gross θ a χ b s n/4)) hs (by positivity) (by positivity))
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
