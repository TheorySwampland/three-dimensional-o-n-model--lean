module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Extend

/-! A physical time-axis realization is needed only on real tests.
The analytic trial along the upper edge is transferred contractively. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet

open MeasureTheory Complex Set Spectral
open Poisson (transform)
open scoped ContDiff Topology ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {σ : Measure ℝ} {Y : (ℝ → ℝ) → E}

theorem extend
    (hY : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ContDiff ℝ ∞ g → HasCompactSupport g →
      ⟪Y f,Y g⟫_ℂ = ∫ x, conj (transform f x) * transform g x ∂σ) :
    ∃ U : Lp ℂ 2 σ →L[ℂ] E, ‖U‖ ≤ 1 ∧
      (∀ (f : ℝ → ℝ) (X : Lp ℂ 2 σ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ⇑X =ᵐ[σ] transform f → U X = Y f) ∧
      ∀ (f g : ℝ → ℝ) (X Z : Lp ℂ 2 σ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ g → HasCompactSupport g →
        ⇑X =ᵐ[σ] transform f → ⇑Z =ᵐ[σ] transform g → ⟪U X,U Z⟫_ℂ = ⟪X,Z⟫_ℂ := by
  let J := {p : (ℝ → ℝ) × Lp ℂ 2 σ // ContDiff ℝ ∞ p.1 ∧ HasCompactSupport p.1 ∧
    ⇑p.2 =ᵐ[σ] transform p.1}
  let v := fun i : J => i.val.2
  let w := fun i : J => Y i.val.1
  have h : UniqueCFT.GNS.Spectrum.Wick.SameGram v w := by
    intro i j
    unfold v w
    rw [hY _ _ i.property.1 i.property.2.1 j.property.1 j.property.2.1,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [i.property.2.2,j.property.2.2] with x hx hy
    rw [hx,hy,RCLike.inner_apply,mul_comm]
  obtain ⟨U,hu,he⟩ := Plane.extend h
  refine ⟨U,hu,fun f X hf hc hX => he ⟨(f,X),hf,hc,hX⟩,?_⟩
  intro f g X Z hf hc hg hd hx hz
  let i : J := ⟨(f,X),hf,hc,hx⟩
  let j : J := ⟨(g,Z),hg,hd,hz⟩
  change ⟪U (v i),U (v j)⟫_ℂ = ⟪v i,v j⟫_ℂ
  rw [he,he]
  exact h i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Packet
