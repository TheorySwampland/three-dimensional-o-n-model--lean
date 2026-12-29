module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Diagonal.Energy

/-! The diagonal in two real orthonormal bases is controlled by the
Gram energy and by the trace norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem norm_transpose_le (U : Matrix I I ℝ) (hu : U * Uᵀ = 1) : ‖Uᵀ‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self Uᵀ
  rw [conjTranspose_eq_transpose_of_trivial,transpose_transpose,hu,← sq] at h
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,← h,one_pow,← l2_opNorm_toEuclideanCLM,map_one]
  exact ContinuousLinearMap.norm_id_le

theorem diag_nuclear (A U V : Matrix I I ℝ) (hu : U * Uᵀ = 1) (hv : V * Vᵀ = 1) :
    (∑ i, |(Uᵀ * A * V) i i|) ≤ nuclear A := by
  let B := Uᵀ * A * V
  let s (i : I) : ℝ := if 0 ≤ B i i then 1 else -1
  let D := diagonal s
  let T := V * D * Uᵀ
  have hU : ‖Uᵀ‖ ≤ 1 := norm_transpose_le U hu
  have hV : ‖V‖ ≤ 1 := by
    have h := norm_transpose_le V hv
    rwa [← conjTranspose_eq_transpose_of_trivial V,l2_opNorm_conjTranspose] at h
  have hD : ‖D‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    simp only [s]
    split_ifs <;> simp
  have hVD : ‖V * D‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right hV (norm_nonneg D)).trans (by simpa only [one_mul] using hD))
  have hT : ‖T‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_right hVD (norm_nonneg Uᵀ)).trans (by simpa only [one_mul] using hU))
  have htrace : (A * T).trace = ∑ i, |B i i| := by
    change (A * (V * D * Uᵀ)).trace = _
    calc
      _ = ((A * V * D) * Uᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᵀ * (A * V * D)).trace := trace_mul_comm _ _
      _ = (B * D).trace := by simp only [B,Matrix.mul_assoc]
      _ = _ := by
        simp only [trace,diag_apply,D,mul_diagonal]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hs : 0 ≤ B i i
        · simp [s,hs,abs_of_nonneg hs]
        · simp [s,hs,abs_of_neg (lt_of_not_ge hs)]
  change (∑ i, |B i i|) ≤ nuclear A
  rw [← htrace]
  exact (le_abs_self _).trans (trace_test A T hT)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
