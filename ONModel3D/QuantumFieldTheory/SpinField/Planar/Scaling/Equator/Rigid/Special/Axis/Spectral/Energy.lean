module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Motion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Translation energy as the first moment of the spectral charge -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Poisson
open scoped ContDiff InnerProductSpace ComplexConjugate

variable {σ : Measure ℝ} {C : ℝ} {g : ℝ → ℝ}

private theorem represent (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) :
    ∃ F : ℝ → ℂ, Integrable F σ ∧ energy q h g = (∫ x, F x ∂σ).im ∧
      (fun x => (F x).im) =ᵐ[σ] fun x => x*‖transform g x‖^2 := by
  let X := profile q (jet q g 0 0) 0 0
  let Y := Complex.I • momentum q X
  obtain ⟨δ,hδ,hg₀⟩ := jet_apply hq hg hc
  refine ⟨_,L2.integrable_inner (𝕜 := ℂ) (transfer q h X) (transfer q h Y),?_,?_⟩
  · rw [energy,L2.inner_def]
  have ha := (Measure.absolutelyContinuous_of_le_smul h).ae_le
    (hg₀ 0 (by simpa using hδ) 0)
  have hb := (Measure.absolutelyContinuous_of_le_smul h).ae_le
    (Lp.coeFn_smul Complex.I (momentum q X))
  have hd := (Measure.absolutelyContinuous_of_le_smul h).ae_le
    (momentum_apply X (jet_momentum hq hg hc))
  filter_upwards [ha,hb,hd,transfer_apply q h X,transfer_apply q h Y] with x h₁ h₂ h₃ h₄ h₅
  change X x = _ at h₁
  simp only [mul_zero,zero_div,Real.exp_zero,one_mul,one_smul,Poisson.squeeze_zero] at h₁
  unfold Y at h₅
  rw [h₄,h₅,RCLike.inner_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,h₁,
    mul_assoc Complex.I,mul_assoc (x:ℂ),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul,Complex.I_mul_im,Complex.ofReal_re]

theorem energy_eq (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) :
    energy q h g = ∫ x, x*‖transform g x‖^2 ∂σ := by
  obtain ⟨F,hi,he,ha⟩ := represent hq hg hc h
  exact he.trans ((integral_im hi).symm.trans (integral_congr_ae ha))

theorem energy_integrable (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) :
    Integrable (fun x => x*‖transform g x‖^2) σ := by
  obtain ⟨F,hi,_,ha⟩ := represent hq hg hc h
  exact hi.im.congr ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
