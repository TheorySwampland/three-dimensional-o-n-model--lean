module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Scalar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The first moment gains four powers per requested moment.
A threshold of size x^(-4-1/p) leaves a whole power of x after
interpolating against the loss of two powers in the doubled norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory

variable {p : ℕ} {x B : ℝ}

private theorem balance (hp : 0 < p) (hb : 0 < B) (hx : 0 < x) (hu : x ≤ 1) :
    ∃ T : ℝ, 0 < T ∧
      B * x^(4*p) * (T^p / T) ≤ B^p * x ∧
      (B * (x⁻¹)^2)^(2*p) / T^p = B^p * x := by
  let z := x ^ (p:ℝ)⁻¹
  have hz : 0 < z := Real.rpow_pos_of_pos hx _
  have hl : z ≤ 1 := Real.rpow_le_one hx.le hu (by positivity)
  have he : z^p = x := Real.rpow_inv_natCast_pow hx.le hp.ne'
  let T := B / (x^4*z)
  have ht : T^p = B^p / (x^(4*p)*x) := by
    unfold T
    rw [div_pow,mul_pow,← pow_mul,he]
  refine ⟨T,by unfold T; positivity,?_,?_⟩
  · rw [ht]
    calc
      _ = B^p * x * (x^2 * z) := by unfold T; field_simp
      _ ≤ B^p * x := mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (sq_nonneg x) hl).trans (pow_le_one₀ hx.le hu))
  rw [ht,mul_pow B,← pow_mul,inv_pow,
    show 2*(2*p) = 4*p by omega,mul_comm (2:ℕ) p,pow_mul,sq]
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ}

theorem interpolate (hp : 0 < p) (hb : 0 ≤ B) (hx : 0 < x) (hu : x ≤ 1)
    (hf : Continuous f) (hz : ∀ y, 0 ≤ f y)
    (hl : (∫ y, f y ∂μ) ≤ B*x^(4*p))
    (hh : (∫ y, f y^(2*p) ∂μ) ≤ (B*(x⁻¹)^2)^(2*p)) :
    (∫ y, f y^p ∂μ) ≤ 2 * B^p * x := by
  rcases hb.eq_or_lt with h | h
  · rw [← h,zero_mul,zero_pow (by positivity)] at hh
    rw [zero_moment hp hf hz hh]
    positivity
  obtain ⟨T,ht,h₁,h₂⟩ := balance hp h hx hu
  refine (split_moment hp hf hz ht).trans ?_
  rw [mul_assoc,two_mul (B^p*x)]
  exact add_le_add ((mul_le_mul_of_nonneg_right hl (by positivity)).trans h₁)
    ((div_le_div_of_nonneg_right hh (by positivity)).trans_eq h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate
