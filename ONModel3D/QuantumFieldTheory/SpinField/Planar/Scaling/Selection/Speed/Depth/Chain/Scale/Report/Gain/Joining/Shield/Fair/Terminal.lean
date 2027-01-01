module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Value
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Apply the signed marked observable to an entire collection of real external activities in its own normalized chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (feeAt)
variable {δ C K : ℝ} {W X : Finset Site} {L : Finset SlotIndex} {J : Finset SlotIndex → ℂ}

open Network Network.Flow MeasureTheory
open Frontier.Letter
open Frontier.Letter.Activation (Record grade)
open Frontier.Letter.Activation.Record (charge divided)
open Acceleration.Support (tensor)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Frontier.Letter.Physical.TreeLaw (gross gross_nonneg)
open Pairing (exponent)
open UniqueCFT.Report (Law)
open Real (exp)

variable {κ W₀ U₀ : Type} [MeasurableSpace W₀] [MeasurableSpace U₀] {F₀ : Frame κ}
    {η θ : Wide} {n : ℕ} {k₀ : ℝ}
    {D₁ : Activation.Record F₀ W₀ η θ k₀ X} {T₀ : Activation.Record.Reading W₀}
    {Ω I Z₀ : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z₀] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z₀}
    {q : Law (I → Z₀)} {c t₀ : ℝ} {g : (I → Z₀) → ℝ}
    {used : U₀ → ℕ} {x : ℕ → N U₀} {K₀ ρ : ℝ}

theorem terminal
    {R₀ : Fin L.card → Type} [∀ i, MeasurableSpace (R₀ i)] (a₀ : ∀ i, R₀ i)
    {ψ : U₀ × (∀ i, R₀ i) → W₀} {β : U₀ × (∀ i, R₀ i) → ℝ}
    (hψ : Measurable ψ) (hβ : Measurable β) (h₁ : ∀ z, |β z| ≤ 1)
    (h : D₁.Decoupled T₀ c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1)
    {d : ℕ} (hn : X.card ≤ n + d*(W.card + volume L))
    (hr : exp (2*charge k₀ δ η θ*|t₀| * d) ≤ 2)
    (hc : exp (2*charge k₀ δ η θ*|t₀|) ≤ 3/2)
    (hu : ∀ z, β z ≠ 0 → D₁.used (ψ z) ≤ used z.1)
    (hx : ∀ j, x j ∈ grade used j)
    (hC : 0 ≤ K₀) (hp : ∀ j, ‖x j‖ ≤ exp θ.val*K₀^j)
    (hd : δ⁻¹*K₀*|t₀| ≤ 1/2) (hρ : 4*(δ⁻¹*K₀) ≤ ρ)
    (ho : W.card = 0 → ∀ j, x (j+1) = 0)
    (e : Fin L.card ≃ ↥L) (v : ∀ i, N (R₀ i))
    (hv : ∀ i, (2:ℝ)^((e i).val.1+(e i).val.2.card) * ‖v i‖ ≤
      ‖Translation.Packet.weight (feeAt C K (e i).val.1) (t₀:ℂ) (e i).val.2‖)
    (he : J L = divided T₀ θ (fun j => N.push ψ β hψ hβ zero_le_one h₁
        (N.product (x j) (tensor a₀ v))) W.card t₀) :
    ‖J L‖ ≤ ((gross θ (q.mean g) (exponent F₀ η c) (charge k₀ δ η θ) t₀ n) / 4 *
      ρ^W.card) * (‖(t₀:ℂ)‖^degree L * payment C K L) := by
  have hz := hq.positive
  have hpos : 0 ≤ ρ := (show 0 ≤ 4*(δ⁻¹*K₀) by positivity).trans hρ
  have ha := q.mean_nonneg fun i => (hg i).1
  let b := charge k₀ δ η θ
  let χ := exponent F₀ η c
  have hg₀ := gross_nonneg (θ := θ) (χ := χ) (b := b) (t := t₀) (n := n) ha
  have hρ' : 2*(δ⁻¹*K₀) ≤ ρ/2 := by linarith only [hρ]
  have hh := h.value a₀ ψ β hψ hβ h₁ hq hg hn hc hu hx hC hp hd hρ' ho v
  have hV : gross θ (q.mean g) χ b t₀ (n + d*(W.card + volume L)) ≤
      gross θ (q.mean g) χ b t₀ n * 2^(W.card + volume L) := by
    rw [gross,gross,Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc (2*b*|t₀|),
      Real.exp_add,mul_comm (2*b*|t₀| * d),Real.exp_natCast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hr _) hg₀
  rw [he]
  refine hh.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hV (by positivity)) (by positivity))
      (prod_nonneg fun _ _ => norm_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (cost e v hv) (by positivity))
  dsimp only [χ,b]
  rw [pow_add,div_pow]
  apply le_of_eq
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
