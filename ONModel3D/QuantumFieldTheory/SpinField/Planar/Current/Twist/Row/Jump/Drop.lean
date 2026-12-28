module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Balance

/-! The one-sixth gain from selecting order K successful instances
but paying order K to the two-thirds in ordinary loss. The estimate
still holds with zero ordinary mass. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open MeasureTheory

variable {P u K A C D T f X H : ℝ}

private theorem powers (hK : 0 < K) :
    (K^(-(1/6):ℝ))^2 * K^2 = K * K^(2/3:ℝ) := by
  calc
    _ = K^(-(1/6:ℝ) * (↑(2:ℕ):ℝ) + ↑(2:ℕ)) := by
      rw [Real.rpow_add hK,Real.rpow_mul_natCast hK.le,Real.rpow_natCast]
    _ = K^(1 + (2/3:ℝ)) := by norm_num
    _ = _ := by rw [Real.rpow_add hK,Real.rpow_one]

private theorem price_square (hK : 0 < K) (hH : 0 ≤ H) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (A T f X : ℝ) :
    A^2 * (H * (T*f)^2 * (C*K*X) * (D*K^(2/3:ℝ)*X)) =
      ((A * Real.sqrt (H*C*D) * K^(-(1/6):ℝ) * T) * X * f)^2 * K^2 := by
  simp only [mul_pow,Real.sq_sqrt (mul_nonneg (mul_nonneg hH hC) hD)]
  have he := congrArg (fun z => A^2 * (H*C*D) * T^2 * X^2 * f^2 * z) (powers hK)
  linarith only [he]

theorem drop_raw {B b Z : ℝ} (hK : 0 < K) (hH : 0 ≤ H) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hf : 0 ≤ f) (hX : 0 ≤ X) (hP : 0 ≤ P) (hu : 0 ≤ u)
    (hZ : 0 ≤ Z) (h : (B * u)^2 ≤ H * (T*f)^2 * b * Z)
    (h₀ : K * P ≤ A * B)
    (h₁ : b ≤ C*K*X)
    (h₂ : Z ≤ D*K^(2/3:ℝ)*X) :
    P*u ≤ (A * Real.sqrt (H*C*D) * K^(-(1/6):ℝ) * T) * X * f := by
  have h₃ := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity))
    h₂ hZ (by positivity))
  have h₄ := pow_le_pow_left₀ (show 0 ≤ K*P*u by positivity)
    (mul_le_mul_of_nonneg_right h₀ hu) 2
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hK)
  rw [← price_square hK hH hC hD]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₃ (sq_nonneg A))
  linarith only [h₄]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B b Z : Ω → ℝ}

theorem drop (hK : 0 < K) (hH : 0 ≤ H) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hA : 0 ≤ A) (hT : 0 ≤ T) (hf : 0 ≤ f) (hX : 0 ≤ X) (hP : 0 ≤ P) (hu : 0 ≤ u)
    (hb : ∀ᵐ ω ∂μ, 0 ≤ b ω) (hZ : ∀ᵐ ω ∂μ, 0 ≤ Z ω)
    (ib : Integrable b μ) (iZ : Integrable Z μ) (iB : Integrable B μ)
    (he : ∀ᵐ ω ∂μ, (B ω * u)^2 ≤ H * (T*f)^2 * b ω * Z ω)
    (h₀ : K * P ≤ A * ∫ ω, B ω ∂μ)
    (h₁ : (∫ ω, b ω ∂μ) ≤ C*K*X)
    (h₂ : (∫ ω, Z ω ∂μ) ≤ D*K^(2/3:ℝ)*X) :
    P*u ≤ (A * Real.sqrt (H*C*D) * K^(-(1/6):ℝ) * T) * X * f := by
  exact drop_raw hK hH hC hD hA hT hf hX hP hu (integral_nonneg_of_ae hZ)
    (balance (mul_nonneg hH (sq_nonneg _)) hb hZ ib iZ iB he) h₀ h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
