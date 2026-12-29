module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Advance
import Mathlib.Analysis.Calculus.Deriv.Add

/-! A derivative of a normalized row has zero total mass.
The two-bit color covariance also differentiates entry by entry.
Subtracting a radial correction against the uniform row preserves
these properties and the local support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Letter
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A]

theorem derivative_zero (P : ℝ → Ω → Law (A × Tag.Bits)) {V : Ω → A × Tag.Bits → ℝ}
    {x : ℝ} (hV : ∀ σ a, HasDerivAt (fun t => (P t σ).mass a) (V σ a) x) (σ : Ω) :
    ∑ a, V σ a = 0 := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hV σ a
  simp only [Law.total] at h
  exact h.unique (hasDerivAt_const _ _)

theorem derivative_color (P : ℝ → Ω → Law (A × Tag.Bits)) {V : Ω → A × Tag.Bits → ℝ}
    {x : ℝ} (hV : ∀ σ a, HasDerivAt (fun t => (P t σ).mass a) (V σ a) x)
    (hP : ∀ t (g : Tag.Color) U, g.Acts U → ∀ σ,
      g.Carries (Tag.marginal (P t σ)) (Tag.marginal (P t (rotateConfig U σ)))) :
    Colored V := by
  intro g U hU σ b
  have hr := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hV σ (a,b)
  have hl := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hV (rotateConfig U σ) (a,g.bits b)
  have he (t : ℝ) : ∑ a, (P t (rotateConfig U σ)).mass (a,g.bits b) =
      ∑ a, (P t σ).mass (a,b) := hP t g U hU σ b
  simp_rw [he] at hl
  exact hl.unique hr

def corrected (P : Ω → Law (A × Tag.Bits)) (V : Ω → A × Tag.Bits → ℝ)
    (B : Ω → ℝ) (σ : Ω) (a : A × Tag.Bits) : ℝ :=
  V σ a - B σ * ((P σ).mass a - (Fintype.card (A × Tag.Bits):ℝ)⁻¹)

theorem corrected_tangent {l : ℕ} {P : Ω → Law (A × Tag.Bits)}
    {V : Ω → A × Tag.Bits → ℝ} {B : Ω → ℝ} (hV : Tangent l V)
    (hp : ∀ a, Continuous (fun σ => (P σ).mass a))
    (hs : ∀ a, DependsOn (fun σ => (P σ).mass a) (box l : Set Site))
    (hP : ∀ (g : Tag.Color) U, g.Acts U → ∀ σ,
      g.Carries (Tag.marginal (P σ)) (Tag.marginal (P (rotateConfig U σ))))
    (hb : Continuous B) (hbs : DependsOn B (box l : Set Site))
    (hB : ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) σ, B (rotateConfig U σ) = B σ) :
    Tangent l (corrected P V B) where
  continuous a := (hV.continuous a).sub (hb.mul ((hp a).sub continuous_const))
  support a := by
    intro σ τ hστ
    simp only [corrected,hV.support a hστ,hbs hστ,hs a hστ]
  zero σ := by
    let _ : Nonempty (A × Tag.Bits) := (P σ).nonempty
    have hcard : (Fintype.card (A × Tag.Bits):ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr Fintype.card_pos).ne'
    have he : ∑ a, ((P σ).mass a - (Fintype.card (A × Tag.Bits):ℝ)⁻¹) = 0 := by
      rw [Finset.sum_sub_distrib,Law.total,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        mul_inv_cancel₀ hcard,sub_self]
    simp only [corrected,Finset.sum_sub_distrib,hV.zero,← Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,he,mul_zero,sub_zero]
  color := by
    intro g U hU σ b
    have he : ∑ a, (P (rotateConfig U σ)).mass (a,g.bits b) = ∑ a, (P σ).mass (a,b) :=
      hP g U hU σ b
    simp only [corrected,Finset.sum_sub_distrib,← Finset.mul_sum,hV.color g U hU σ b,hB U σ,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Private
end
