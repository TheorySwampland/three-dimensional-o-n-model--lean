module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test

/-! Each matrix in a normalized positive reflection expansion has trace
norm at most one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
private theorem trace_test_sum (X : J → Matrix I I ℝ) (Z : Matrix I I ℝ) :
    (reflected X * (Z ⊗ₖ Z)).trace = ∑ i, (X i * Z).trace^2 := by
  simp only [reflected,Matrix.sum_mul,trace_sum,← mul_kronecker_mul,trace_kronecker,pow_two]

theorem entry (X : J → Matrix I I ℝ) (hx : 0 ≤ reflected X) (ht : (reflected X).trace = 1)
    (j : J) : nuclear (X j) ≤ 1 := by
  obtain ⟨Z,hZ,hj⟩ := trace_attain (X j)
  have he : nuclear (reflected X) = (reflected X).trace := by
    have hs : (reflected X)ᵀ = reflected X := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hx.posSemidef.isHermitian.eq
    rw [nuclear,hs,CFC.sqrt_unique rfl hx]
  have hsum : (∑ i, (X i * Z).trace^2) ≤ 1 := by
    rw [← trace_test_sum X Z]
    calc
      _ ≤ |(reflected X * (Z ⊗ₖ Z)).trace| := le_abs_self _
      _ ≤ nuclear (reflected X) := trace_test _ _ (kron_contraction hZ hZ)
      _ = 1 := he.trans ht
  have hsq : nuclear (X j)^2 ≤ 1 := by
    rw [← hj]
    refine le_trans ?_ hsum
    exact single_le_sum (fun (i : J) _ => sq_nonneg (X i * Z).trace) (mem_univ j)
  apply (sq_le_sq₀ (nuclear_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact hsq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
end
