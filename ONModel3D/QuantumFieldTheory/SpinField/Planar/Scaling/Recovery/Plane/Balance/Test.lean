module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test.Polar
import UniqueCFT.Entropy.Contact.Scalar

/-! The trace norm is the largest real trace pairing with a
Euclidean contraction, attained by the transpose of the polar factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem positive_trace_test {P : Matrix I I ℝ} (hP : P.PosSemidef)
    {B : Matrix I I ℝ} (hB : ‖B‖ ≤ 1) :
    |Matrix.trace (P * B)| ≤ Matrix.trace P := by
  have htr := hP.trace_nonneg
  rcases htr.eq_or_lt with hz | hp
  · rw [hP.trace_eq_zero_iff.mp hz.symm,Matrix.zero_mul,trace_zero,abs_zero]
  let ρ := (P.trace)⁻¹ • P
  have hρ : ρ.PosSemidef := hP.smul (inv_nonneg.mpr htr)
  have h1 : ρ.trace = 1 := by
    simp only [ρ,trace_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  have h := (UniqueCFT.Entropy.Kosaki.abs_trace_state_mul_le hρ h1 B).trans hB
  apply (inv_mul_le_one₀ hp).mp
  simpa only [ρ,Matrix.smul_mul,trace_smul,smul_eq_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr htr)] using h

theorem trace_test (A B : Matrix I I ℝ) (hB : ‖B‖ ≤ 1) :
    |Matrix.trace (A * B)| ≤ nuclear A := by
  obtain ⟨X,hX,hXA,_⟩ := polar A
  have hBX : ‖B * X‖ ≤ 1 :=
    (norm_mul_le B X).trans ((mul_le_of_le_one_left (norm_nonneg X) hB).trans hX)
  unfold nuclear
  conv_lhs => rw [← hXA,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]
  exact positive_trace_test (CFC.sqrt_nonneg (Aᵀ * A)).posSemidef hBX

theorem trace_attain (A : Matrix I I ℝ) :
    ∃ B : Matrix I I ℝ, ‖B‖ ≤ 1 ∧ Matrix.trace (A * B) = nuclear A := by
  obtain ⟨X,hX,_,hXA⟩ := polar A
  refine ⟨Xᵀ,?_,?_⟩
  · rwa [← conjTranspose_eq_transpose_of_trivial X,l2_opNorm_conjTranspose]
  rw [trace_mul_comm,hXA,nuclear]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
