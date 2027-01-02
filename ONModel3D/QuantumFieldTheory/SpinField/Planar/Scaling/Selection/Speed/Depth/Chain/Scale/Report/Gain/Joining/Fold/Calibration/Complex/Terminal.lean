module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Envelope
import Mathlib.Tactic.Positivity

/-! Continue the actual terminal reading and its graded inputs on one common disk, allowing an empty tuple of slots. -/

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
set_option maxHeartbeats 2800000 in
theorem complex_terminal
    {R₀ : Fin L.card → Type} [∀ i, MeasurableSpace (R₀ i)] (a₀ : ∀ i, R₀ i)
    {ψ : U₀ × (∀ i, R₀ i) → W₀} {β : U₀ × (∀ i, R₀ i) → ℝ}
    (hψ : Measurable ψ) (hβ : Measurable β) (h₁ : ∀ z, |β z| ≤ 1)
    (h : D₁.Decoupled T₀ c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1)
    {d : ℕ} (hn : X.card ≤ n + d*(W.card + volume L))
    (hs : 0 < s) (hr : exp (4*charge k₀ δ η θ*s*d) ≤ 2)
    (hc : exp (2*charge k₀ δ η θ*s) ≤ 3/2)
    (hu : ∀ z, β z ≠ 0 → D₁.used (ψ z) ≤ used z.1)
    (hx : ∀ j, x j ∈ grade used j)
    (hC : 0 ≤ K₀) (hp : ∀ j, ‖x j‖ ≤ exp θ.val*K₀^j)
    (hd : δ⁻¹*K₀*s ≤ 1/2) (hρ : 2*(δ⁻¹*K₀) ≤ ρ)
    (hL : Complete H L) (e : Fin L.card ≃ ↥L)
    (v : ℂ → ∀ i, Hull (N (R₀ i)))
    (hv : ∀ i, ∀ z ∈ ball (0:ℂ) s, AnalyticAt ℂ (fun w => v w i) z)
    (hslot : ∀ z ∈ ball (0:ℂ) s, ∀ i, (2:ℝ)^((e i).val.1+(e i).val.2.card) * ‖v z i‖ ≤
      ‖Translation.Packet.weight (feeAt C K (e i).val.1) z (e i).val.2‖) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 s) ∧
      (∀ t : ℝ, ∀ y : ∀ i, N (R₀ i), v t = (fun i => embed _ (y i)) →
        J t = divided T₀ θ (fun j => N.push ψ β hψ hβ zero_le_one h₁
          (N.product (x j) (tensor a₀ y))) W.card t) ∧
      ∀ z ∈ ball (0:ℂ) s,
        ‖J z‖ ≤ (2*gross θ (q.mean g) (exponent F₀ η c) (charge k₀ δ η θ) s n/4 *
          ρ^W.card) * (‖z‖^degree L * payment C K L) := by
  let A := fun j => attach a₀ ψ β hψ hβ h₁ (x j)
  have ha : ∀ j y, A j y ∈ grade D₁.used j := fun j =>
    attach_grade a₀ ψ β hψ hβ h₁ hu (hx j)
  have hb (j) : ‖A j‖ ≤ exp θ.val*K₀^j := (attach_bound ..).trans (hp j)
  have hv' (z : ℂ) (hz : z ∈ ball (0:ℂ) s) : AnalyticAt ℂ v z :=
    analyticAt_pi_iff.mpr fun i => hv i z hz
  have hu' (z : ℂ) (hz : z ∈ ball (0:ℂ) s) :
      slotPrice (v z) ≤ s^degree L * payment C K L := hL.envelope hs e _ hz (hslot z hz)
  obtain ⟨hm,ht⟩ := h.moving hq hg hn hs hc ha hC hb hd W.card hv'
    (by unfold payment; positivity) hu'
  refine ⟨_,hm,fun t y hy => Record.moving_real T₀ θ A W.card hy,?_⟩
  intro z hz
  refine (ht z hz).trans ?_
  exact hL.budget (q.mean_nonneg fun i => (hg i).1) (by rwa [abs_of_pos hs]) hC hq.positive
    hρ e _ (hslot z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
