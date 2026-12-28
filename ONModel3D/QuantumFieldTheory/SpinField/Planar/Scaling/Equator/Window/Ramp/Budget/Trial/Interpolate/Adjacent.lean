module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The norm of a difference is bounded by two adjacent smooth
terms. The same high-moment bound holds with four times the scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory Finset

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f g z : Ω → ℝ} {p : ℕ} {B : ℝ}

theorem adjacent (hp : 0 < p) (hb : 0 ≤ B)
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∀ x, 0 ≤ f x) (hg' : ∀ x, 0 ≤ g x)
    (hz : ∀ x, 0 ≤ z x) (hu : ∀ x, z x ≤ f x + g x)
    (h₁ : (∫ x, f x ^ p ∂μ) ≤ B^p) (h₂ : (∫ x, g x ^ p ∂μ) ≤ B^p) :
    (∫ x, z x ^ p ∂μ) ≤ (4*B)^p := by
  have he (x : Ω) : z x ^ p ≤ (2:ℝ)^p * (f x ^ p + g x ^ p) := by
    rw [mul_add,← mul_pow,← mul_pow]
    rcases le_total (f x) (g x) with h | h
    · exact (pow_le_pow_left₀ (hz x) (show z x ≤ 2*g x by linarith only [hu x,h]) _).trans
        (le_add_of_nonneg_left (pow_nonneg (mul_nonneg zero_le_two (hf' x)) _))
    exact (pow_le_pow_left₀ (hz x) (show z x ≤ 2*f x by linarith only [hu x,h]) _).trans
      (le_add_of_nonneg_right (pow_nonneg (mul_nonneg zero_le_two (hg' x)) _))
  have hi := int (μ := μ) hf p
  have hj := int (μ := μ) hg p
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => pow_nonneg (hz x) p)
    ((hi.add hj).const_mul ((2:ℝ)^p)) (ae_of_all _ he)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul,integral_add hi hj]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ (2:ℝ)^p)).trans ?_
  have ht : (2:ℝ) ≤ 2^p := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_two (α := ℝ)) hp
  rw [← two_mul,show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate
