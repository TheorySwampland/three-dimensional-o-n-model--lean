module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport.Gram

/-! Reciprocal positive congruences preserve fidelity; nonnegative
scalar factors scale it by their square roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]
    {P Q : Matrix I I ℝ}

theorem fidelity_change (hp : 0 ≤ P) (hq : 0 ≤ Q)
    {D : Matrix I I ℝ} (hd : D.PosDef) :
    fidelity (D*P*D) (D⁻¹*Q*D⁻¹) = fidelity P Q := by
  let S := CFC.sqrt P
  let T := CFC.sqrt Q
  have hDt : Dᵀ = D := by
    rw [← conjTranspose_eq_transpose_of_trivial D]
    exact hd.isHermitian.eq
  have hDit : (D⁻¹)ᵀ = D⁻¹ := by rw [transpose_nonsing_inv,hDt]
  have hA : (S*D)ᵀ * (S*D) = D*P*D := by
    rw [transpose_mul,hDt,sqrt_symmetric]
    calc
      _ = D*(S*S)*D := by simp only [S,Matrix.mul_assoc]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self P hp]
  have hB : (T*D⁻¹)ᵀ * (T*D⁻¹) = D⁻¹*Q*D⁻¹ := by
    rw [transpose_mul,hDit,sqrt_symmetric]
    calc
      _ = D⁻¹*(T*T)*D⁻¹ := by simp only [T,Matrix.mul_assoc]
      _ = _ := by rw [CFC.sqrt_mul_sqrt_self Q hq]
  have hAB : (S*D)*(T*D⁻¹)ᵀ = S*T := by
    rw [transpose_mul,hDit,sqrt_symmetric]
    calc
      _ = S*(D*D⁻¹)*T := by simp only [T,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.mul_nonsing_inv D ((D.isUnit_iff_isUnit_det).mp hd.isUnit),
        Matrix.mul_one]
  rw [← hA,← hB,fidelity_gram,hAB]
  rfl

private theorem sqrt_scale (hp : 0 ≤ P) {a : ℝ} (ha : 0 ≤ a) :
    CFC.sqrt (a • P) = Real.sqrt a • CFC.sqrt P := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Real.mul_self_sqrt ha,
      CFC.sqrt_mul_sqrt_self P hp]
  · exact ((CFC.sqrt_nonneg P).posSemidef.smul (Real.sqrt_nonneg a)).nonneg

private theorem nuclear_scale (A : Matrix I I ℝ) {a : ℝ} (ha : 0 ≤ a) :
    nuclear (a • A) = a * nuclear A := by
  have hA : 0 ≤ Aᵀ*A := by
    rw [← conjTranspose_eq_transpose_of_trivial A]
    exact (posSemidef_conjTranspose_mul_self A).nonneg
  simp only [nuclear,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [sqrt_scale hA (mul_nonneg ha ha),Real.sqrt_mul_self ha,trace_smul,smul_eq_mul]

theorem fidelity_smul (hp : 0 ≤ P) (hq : 0 ≤ Q) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fidelity (a • P) (b • Q) = Real.sqrt a * Real.sqrt b * fidelity P Q := by
  rw [fidelity,sqrt_scale hp ha,sqrt_scale hq hb,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    nuclear_scale _ (mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
