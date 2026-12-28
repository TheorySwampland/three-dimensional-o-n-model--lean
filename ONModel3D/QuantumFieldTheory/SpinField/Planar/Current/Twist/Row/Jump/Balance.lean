module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gain
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy–Schwarz for a measure of selected prefixes. Neither
the total mass of the prefixes nor the ordinary mass at a selected
window is required to be strictly positive. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory

theorem quadratic {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b^2 ≤ a*c)
    (r : ℝ) : 0 ≤ a*(r*r) + (-2*b)*r + c := by
  rcases ha.eq_or_lt with ha|ha
  · rw [← ha,zero_mul] at h
    have hb : b = 0 := by nlinarith only [h]
    simpa only [← ha,hb,zero_mul,mul_zero,zero_add] using hc
  apply nonneg_of_mul_nonneg_right _ ha
  nlinarith only [sq_nonneg (a*r-b),h]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B b Z : Ω → ℝ} {D u : ℝ}

theorem balance (hD : 0 ≤ D) (hb : ∀ᵐ ω ∂μ, 0 ≤ b ω)
    (hZ : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (ib : Integrable b μ) (iZ : Integrable Z μ)
    (iB : Integrable B μ) (he : ∀ᵐ ω ∂μ, (B ω * u)^2 ≤ D * b ω * Z ω) :
    ((∫ ω, B ω ∂μ) * u)^2 ≤ D * (∫ ω, b ω ∂μ) * ∫ ω, Z ω ∂μ := by
  have he' : ∀ r : ℝ, 0 ≤ (∫ ω, b ω ∂μ) * (r*r) +
      (-2 * ((∫ ω, B ω ∂μ) * u)) * r + D * (∫ ω, Z ω ∂μ) := by
    intro r
    rw [← integral_mul_const,← integral_mul_const,← integral_const_mul,
      ← integral_mul_const,← integral_const_mul]
    have i : Integrable (fun ω => b ω * (r*r) + -2 * (B ω*u) * r) μ :=
      (ib.mul_const (r*r)).add (((iB.mul_const u).const_mul (-2)).mul_const r)
    rw [← integral_add (ib.mul_const _) (((iB.mul_const _).const_mul _).mul_const _),
      ← integral_add i (iZ.const_mul _)]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hb,hZ,he] with ω h₁ h₂ h₃
    exact quadratic h₁ (mul_nonneg hD h₂) (h₃.trans_eq (by ring)) r
  have h := discrim_le_zero he'
  unfold discrim at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
