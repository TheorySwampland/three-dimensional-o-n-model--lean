module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Tensor

/-! A real magnetic reading of a frozen tuple pays only the norms of the attached measures. -/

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

open Acceleration.Support (tensor tensor_bound)
variable {U : Type} [MeasurableSpace U] {R : Fin p → Type} [∀ i, MeasurableSpace (R i)]
    (a : ∀ i, R i)
    (ψ : U × (∀ i, R i) → W) (b : U × (∀ i, R i) → ℝ)
    (hψ : Measurable ψ) (hb : Measurable b) (h₁ : ∀ z, |b z| ≤ 1)

variable {used : U → ℕ} {x : ℕ → N U}
    (h : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1) (hn : X.card ≤ n)
    (hc : exp (2*charge B δ η θ*|t|) ≤ 3/2)
    (hu : ∀ z, b z ≠ 0 → D.used (ψ z) ≤ used z.1)
    (hx : ∀ j, x j ∈ grade used j)
    (hC : 0 ≤ C) (hp : ∀ j, ‖x j‖ ≤ exp θ.val*C^j)
    (hd : δ⁻¹*C*|t| ≤ 1/2) (hρ : 2*(δ⁻¹*C) ≤ ρ)
    (ho : m = 0 → ∀ j, x (j+1) = 0)
include h hq hg hn hc hu hx hC hp hd hρ ho

theorem Decoupled.value (v : ∀ i, N (R i)) :
    ‖Record.divided T θ (fun j => N.push ψ b hψ hb zero_le_one h₁
        (N.product (x j) (tensor a v))) m t‖ ≤
      (gross θ (q.mean g) (exponent F η c) (charge B δ η θ) t n / 4 * ρ^m) * ∏ i, ‖v i‖ := by
  have hh (j : ℕ) : ‖attach a ψ b hψ hb h₁ (x j)‖ ≤ exp θ.val*C^j :=
    (attach_bound ..).trans (hp j)
  obtain ⟨V,hV,he⟩ := h.functional (A := fun j => attach a ψ b hψ hb h₁ (x j))
    hq hg hn hc (fun j => attach_grade a ψ b hψ hb h₁ hu (hx j)) hC hh hd hρ
    (fun hm j => by rw [ho hm j,attach_zero])
  change ‖Record.divided T θ (fun j => attach a ψ b hψ hb h₁ (x j) v) m t‖ ≤ _
  rw [← he,Complex.norm_real]
  exact (V.le_opNorm v).trans (mul_le_mul_of_nonneg_right hV (prod_nonneg fun _ _ => norm_nonneg _))

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
