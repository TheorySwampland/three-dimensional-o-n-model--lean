module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Control
import Mathlib.Tactic.Ring

/-! The time translation contributes the zeroth angular coefficient.
Two perpendicular directions fix both remaining harmonics. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost

open MeasureTheory
open scoped Real

variable {μ : Measure Sample} {A : Sample → ℂ} {t e : ℝ}

private theorem split (A : Sample → ℂ) (θ t : ℝ) (p : Sample) :
    tangent A initial (odd θ t) p =
      tangent A initial frequency p * (t/2 : ℝ) +
      (tangent A initial (odd 0 t) p - tangent A initial frequency p * (t/2 : ℝ)) * Real.cos θ +
      (tangent A initial (odd (π/2) t) p - tangent A initial frequency p * (t/2 : ℝ)) * Real.sin θ := by
  simp only [tangent, odd, frequency, Turn.slope, Real.cos_zero, Real.sin_zero,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

theorem harmonics
    (hf : Integrable (tangent A initial frequency) μ)
    (hg : ∀ θ, Integrable (tangent A initial (odd θ t)) μ)
    (he : (∫ p, tangent A initial frequency p ∂μ) = (e:ℂ)) :
    ∃ b c : ℝ, ∀ θ,
      (Complex.I * ∫ p, tangent A initial (odd θ t) p ∂μ).im =
        t*e/2 + b * Real.cos θ + c * Real.sin θ := by
  let r := fun θ => ∫ p, tangent A initial (odd θ t) p ∂μ
  refine ⟨(r 0).re - t*e/2,(r (π/2)).re - t*e/2,fun θ => ?_⟩
  have h₀ := hf.mul_const (↑(t/2 : ℝ) : ℂ)
  have h₁ := ((hg 0).sub' h₀).mul_const (↑(Real.cos θ) : ℂ)
  have h₂ := ((hg (π/2)).sub' h₀).mul_const (↑(Real.sin θ) : ℂ)
  have h := integral_congr_ae (μ := μ) (.of_forall (split A θ t))
  erw [integral_add (h₀.add h₁) h₂] at h
  simp only [Pi.add_apply] at h
  rw [integral_add h₀ h₁,integral_mul_const,
    integral_mul_const,integral_mul_const,integral_sub (hg 0) h₀,integral_sub (hg (π/2)) h₀,
    integral_mul_const,he] at h
  rw [h, Complex.I_mul_im]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, r]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost
