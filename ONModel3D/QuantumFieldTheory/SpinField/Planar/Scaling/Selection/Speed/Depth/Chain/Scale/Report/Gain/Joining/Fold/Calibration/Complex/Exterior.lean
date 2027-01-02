module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Complex.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Measure.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Variation
import Mathlib.Tactic.Positivity

/-! Preserve the measured real-axis values while absorbing the diameter of the marked sites into the fixed test price. -/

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

open Translation.Packet (price)
open Translation.Reversal.Direct (gross_price)

set_option maxHeartbeats 3000000 in
theorem paid_terminal {l : Filter ℝ}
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
      ‖Translation.Packet.weight (feeAt C K (e i).val.1) z (e i).val.2‖)
    {a k : ℕ} {B : ℝ} (hB : 2*charge k₀ δ η θ*k ≤ B) (hk : n ≤ k*(a+1))
    {y : ℝ → ℂ} {u : ℝ → ∀ i, N (R₀ i)}
    (he : ∀ᶠ t : ℝ in l, v t = fun i => embed _ (u t i))
    (hy : ∀ᶠ t : ℝ in l,
      y t = divided T₀ θ (fun j => N.push ψ β hψ hβ zero_le_one h₁
        (N.product (x j) (tensor a₀ (u t)))) W.card t) :
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 s) ∧
      (∀ᶠ t : ℝ in l, J t = y t) ∧
      ∀ z ∈ ball (0:ℂ) s, ‖J z‖ ≤ 16*exp θ.val * Translation.Packet.price B s a *
        (ρ^W.card * (‖z‖^degree L * payment C K L)) := by
  obtain ⟨J,hj,h₀,hj'⟩ := complex_terminal a₀ hψ hβ h₁ h hq hg hn hs hr hc hu
    hx hC hp hd hρ hL e v hv hslot
  refine ⟨J,hj,?_,fun z hz => ?_⟩
  · filter_upwards [he,hy] with t ht ht'
    exact (h₀ t _ ht).trans ht'.symm
  have hχ := (Record.exponent_range F₀ h.width h.positive).1.le
  have hb := Record.charge_nonneg D₁ hq.positive
  have hm : q.mean g ∈ Set.Icc (0:ℝ) 1 :=
    ⟨q.mean_nonneg fun i => (hg i).1,q.mean_le fun i => (hg i).2⟩
  have hδ := hq.positive
  have hρ' := (show 0 ≤ 2*(δ⁻¹*K₀) by positivity).trans hρ
  refine (hj' z hz).trans ?_
  rw [mul_assoc _ (ρ^W.card)]
  exact mul_le_mul_of_nonneg_right (gross_price hm hχ hb hs.le le_rfl hB hk)
    (by unfold payment; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
