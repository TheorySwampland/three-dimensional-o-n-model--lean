module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport.Gram

/-! Transform the coefficients of a reflected heat expansion by
one positive normalization and a common operator on the two factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J : Type*}

def factor (X : J → Matrix I I ℝ) (α : J → ℝ) (j : J) : Matrix I I ℝ :=
  Real.sqrt (α j) • X j

variable [Fintype I]

def adjusted (X : J → Matrix I I ℝ) (α : J → ℝ)
    (D : Matrix I I ℝ) (z : ℝ) (j : J) : Matrix I I ℝ :=
  (Real.sqrt (α j) / Real.sqrt z) • (D * X j * D)

theorem reflected_adjusted [Fintype J] (X : J → Matrix I I ℝ) (α : J → ℝ)
    (D : Matrix I I ℝ) (z : ℝ) (hz : 0 < z) :
    reflected (adjusted X α D z) =
      z⁻¹ • ((D ⊗ₖ D) * reflected (factor X α) * (D ⊗ₖ D)) := by
  have ha (j : J) : adjusted X α D z j =
      (Real.sqrt z)⁻¹ • (D * factor X α j * D) := by
    simp only [adjusted,factor,div_eq_mul_inv,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    rw [mul_comm (Real.sqrt z)⁻¹]
  have hz' : (Real.sqrt z)⁻¹ * (Real.sqrt z)⁻¹ = z⁻¹ := by
    rw [← _root_.mul_inv_rev,Real.mul_self_sqrt hz.le]
  simp only [reflected,ha,smul_kronecker,kronecker_smul,smul_smul,hz',
    ← mul_kronecker_mul,Matrix.mul_sum,Matrix.sum_mul,Finset.smul_sum]

variable [DecidableEq I]

private theorem nuclear_sandwich (A D : Matrix I I ℝ) :
    nuclear (D*A*D) ≤ ‖D‖^2 * nuclear A := by
  by_cases hd : D = 0
  · have h0 : nuclear (0 : Matrix I I ℝ) = 0 := by
      simpa only [zero_smul,zero_mul] using nuclear_scale A (a := 0) le_rfl
    simp only [hd,h0,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,le_refl]
  let U := ‖D‖⁻¹ • D
  have hU : ‖U‖ ≤ 1 := by
    simp only [U,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg D)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd),le_refl]
  have he : D = ‖D‖ • U := by
    simp only [U,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hd),one_smul]
  calc
    nuclear (D*A*D) = ‖D‖^2 * nuclear (U*A*U) := by
      conv_lhs => rw [he]
      rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,← pow_two,
        nuclear_scale _ (sq_nonneg _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (nuclear_mul_contractions A hU hU) (sq_nonneg _)

theorem nuclear_adjusted (X : J → Matrix I I ℝ) (α : J → ℝ)
    (D : Matrix I I ℝ) (z : ℝ) (j : J) (hz : 0 < z) :
    nuclear (adjusted X α D z j) ≤
      Real.sqrt (α j) / Real.sqrt z * (‖D‖^2 * nuclear (X j)) := by
  have h : 0 ≤ Real.sqrt (α j) / Real.sqrt z :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hz).le
  rw [adjusted,nuclear_scale _ h]
  exact mul_le_mul_of_nonneg_left (nuclear_sandwich (X j) D) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
end
