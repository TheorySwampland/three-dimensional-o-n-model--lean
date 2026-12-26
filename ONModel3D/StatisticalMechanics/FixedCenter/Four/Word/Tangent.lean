module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Sum

/-! The tangent bound for comparing two scalar pressures. An additive error in the tilted first moment becomes an additive error in the logarithmic moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word


open MeasureTheory
open Five.Change (Moment)

theorem exp_tangent (x y c : ℝ) :
    Real.exp x + y * Real.exp x + c * Real.exp x - x * Real.exp x ≤
      Real.exp c * Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c + y - x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel, Real.exp_add] at h
  linarith only [h]

theorem tangent_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {B C : ℝ}
    (hx : Integrable (fun ω => Real.exp (X ω)) μ) (hy : Moment μ Y B)
    (h₁ : Integrable (fun ω => X ω * Real.exp (X ω)) μ)
    (h₂ : Integrable (fun ω => Y ω * Real.exp (X ω)) μ)
    (h : (∫ ω, X ω * Real.exp (X ω) ∂μ) ≤
      (∫ ω, Y ω * Real.exp (X ω) ∂μ) + C * ∫ ω, Real.exp (X ω) ∂μ) :
    Moment μ X (B + C) := by
  have he := integral_mono (((hx.add h₂).add (hx.const_mul C)).sub' h₁)
    (hy.integrable.const_mul (Real.exp C)) (fun ω => exp_tangent (X ω) (Y ω) C)
  erw [integral_sub ((hx.add h₂).add (hx.const_mul C)) h₁,
    integral_add (hx.add h₂) (hx.const_mul C), integral_add hx h₂,
    integral_const_mul, integral_const_mul] at he
  apply Moment.of_integral hx
  rw [add_comm B, Real.exp_add]
  exact le_trans (by linarith only [h, he]) (mul_le_mul_of_nonneg_left hy.integral_le
    (Real.exp_pos C).le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
