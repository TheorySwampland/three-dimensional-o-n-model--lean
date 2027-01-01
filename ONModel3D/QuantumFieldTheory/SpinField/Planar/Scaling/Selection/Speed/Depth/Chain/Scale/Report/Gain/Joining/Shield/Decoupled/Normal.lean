module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Test

/-! A signed physical reading of frozen activities remains an actual bounded measurable test in each individual slot after both power series are summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open UniqueCFT.Report (Law)
open Real (exp)
open Function (update)
open Acceleration.Support (tensor)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site} {n : ℕ}
    {D : Record F W η θ B X} {T : Reading W} {δ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c t : ℝ} {g : (I → Z) → ℝ}

variable {C ρ : ℝ} {m p : ℕ}
    {U : Type} [MeasurableSpace U] {R : Fin p → Type} [∀ i, MeasurableSpace (R i)]
    (a : ∀ i, R i)
    (ψ : U × (∀ i, R i) → W) (b : U × (∀ i, R i) → ℝ)
    (hψ : Measurable ψ) (hb : Measurable b) (h₁ : ∀ z, |b z| ≤ 1)
    {used : U → ℕ} {x : ℕ → N U}

theorem Decoupled.measured
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hu : ∀ z, b z ≠ 0 → D.used (ψ z) ≤ used z.1)
    (hx : ∀ j, x j ∈ grade used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖x j‖ ≤ exp θ.val*C^j)
    (hd : δ⁻¹*C*|t| ≤ 1/2) (hρ : 2*(δ⁻¹*C) ≤ ρ)
    (ho : m = 0 → ∀ j, x (j+1) = 0) :
    ∃ V : ContinuousMultilinearMap ℝ (fun i => N (R i)) ℝ,
      (∀ v i, Tested (fun M => V (update v i M))) ∧
      ∀ v, (V v : ℂ) = Record.divided T θ (fun j => N.push ψ b hψ hb zero_le_one h₁
        (N.product (x j) (tensor a v))) m t := by
  let A := fun j => attach a ψ b hψ hb h₁ (x j)
  have hA (j) (v) : A j v ∈ grade D.used j := attach_grade a ψ b hψ hb h₁ hu (hx j) v
  have hN (j) : ‖A j‖ ≤ exp θ.val*C^j := (attach_bound ..).trans (hp j)
  have hZ (hm : m = 0) (j) : A (j+1) = 0 := by
    unfold A
    rw [ho hm j,attach_zero]
  obtain ⟨V,_,he⟩ := h.functional hq hg hn hc hA hC hN hd hρ hZ
  refine ⟨V,fun v i => ?_,he⟩
  have hh (M) : V (update v i M) = ∑' z, values T θ A t m (update v i M) z :=
    Complex.ofReal_injective ((he _).trans
      (h.values_eq hq hg hn hc hA hC hN hd m _).symm)
  rw [funext hh]
  exact tested_sum (f := fun z M => values T θ A t m (update v i M) z)
    (tested_values a ψ b hψ hb h₁ x v i T θ t m)
    (fun M => h.values_sum hq hg hn hc hA hC hN hd m _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
