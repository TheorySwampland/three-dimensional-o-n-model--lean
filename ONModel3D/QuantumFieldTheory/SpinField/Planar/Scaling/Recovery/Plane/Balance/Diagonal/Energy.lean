module

public import Mathlib.Analysis.Matrix.Order

/-! The diagonal energy in two real orthonormal bases is bounded by
the full Gram energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem diag_energy (A U V : Matrix I I ℝ) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) :
    (∑ i, ((Uᵀ * A * V) i i)^2) ≤ (Aᵀ * A).trace := by
  let B := Uᵀ * A * V
  have hB : Bᵀ * B = Vᵀ * (Aᵀ * A) * V := by
    simp only [B,transpose_mul,transpose_transpose]
    calc
      _ = (Vᵀ * Aᵀ) * (U * Uᵀ) * A * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  calc
    (∑ i, (B i i)^2) ≤ (Bᵀ * B).trace := by
      simp only [trace,diag_apply,Matrix.mul_apply,transpose_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [pow_two] using
        (Finset.single_le_sum (s := Finset.univ) (fun j _ => mul_self_nonneg (B j i)) (Finset.mem_univ i))
    _ = _ := by
      rw [hB,trace_mul_comm (Vᵀ * (Aᵀ * A)) V,← Matrix.mul_assoc,hv,Matrix.one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
