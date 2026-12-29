module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Lift

/-! Pair every ordered pair of letters of the finite word.
The joint reading uses one trace. In the reference reading
the two marginal traces factor before taking the real part. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift

open UniqueCFT.Entropy Matrix
open scoped Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] {n : ℕ}

theorem sum_expect (ρ : Matrix I I ℝ) (X : Fin n → Matrix I I ℂ) :
    expect ρ (∑ j, X j) = ∑ j, expect ρ (X j) := by
  rw [expect,Matrix.mul_sum,Matrix.trace_sum]
  rfl

omit [Fintype I] [Fintype J] in
private theorem star_tensor (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    star (X ⊗ₖ Y) = star X ⊗ₖ star Y := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.star_apply,kronecker_apply,star_mul,mul_comm]

theorem product_expect (ρ : Matrix (I × J) (I × J) ℝ)
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) :
    expect (Mutual.product ρ) (X ⊗ₖ Y) = expect (traceRight ρ) X * expect (traceLeft ρ) Y := by
  have h : (Mutual.product ρ).map Complex.ofReal =
      (traceRight ρ).map Complex.ofReal ⊗ₖ (traceLeft ρ).map Complex.ofReal := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Mutual.product,Matrix.map_apply,kronecker_apply,Complex.ofReal_mul]
  rw [expect,h,← mul_kronecker_mul,trace_kronecker]
  rfl

theorem sum_triple (ρ : Matrix (I × J) (I × J) ℝ)
    (X : Fin n → Matrix I I ℂ) (Y : Fin n → Matrix J J ℂ) :
    triple ρ (∑ j, X j ⊗ₖ Y j) =
      ((∑ j, expect ρ (X j ⊗ₖ Y j)).re,
       (∑ j, ∑ k, expect ρ ((star (X j) * X k) ⊗ₖ (star (Y j) * Y k))).re,
       (∑ j, ∑ k, expect (traceRight ρ) (X j * star (X k)) *
         expect (traceLeft ρ) (Y j * star (Y k))).re) := by
  simp only [triple,star_sum,Matrix.sum_mul]
  simp only [Matrix.mul_sum,sum_expect,
    star_tensor,← mul_kronecker_mul,product_expect]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift
