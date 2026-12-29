module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ball

/-! The Frobenius dual test of a positive reshuffling is a positive
multiple of the original matrix, with a separate zero case. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open scoped MatrixOrder

variable {I : Type} [Fintype I]

theorem attain {Z : Matrix (D I) (D I) ℝ} (hz : 0 ≤ reshuffle Z) :
    ∃ Y ∈ ball I, (Yᵀ*Z).trace = Real.sqrt (Zᵀ*Z).trace := by
  let g := (Zᵀ*Z).trace
  have hg : 0 ≤ g := by
    simpa only [g,conjTranspose_eq_transpose_of_trivial] using
      (posSemidef_conjTranspose_mul_self Z).trace_nonneg
  by_cases h0 : g = 0
  · refine ⟨0,zero_mem_ball I,?_⟩
    change (0ᵀ*Z).trace = Real.sqrt g
    simp only [transpose_zero,Matrix.zero_mul,trace_zero,h0,Real.sqrt_zero]
  let r := Real.sqrt g
  have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne hg (Ne.symm h0))
  have hsq : r*r = g := Real.mul_self_sqrt hg
  let Y := r⁻¹ • Z
  refine ⟨Y,⟨?_,?_⟩,?_⟩
  · change 0 ≤ reshuffle (r⁻¹ • Z)
    rw [reshuffle_smul]
    exact (hz.posSemidef.smul (inv_nonneg.mpr hr.le)).nonneg
  · have ht : (Yᵀ*Y).trace = r⁻¹ * r⁻¹ * g := by
      simp only [Y,transpose_smul,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_assoc,g]
    rw [ht,← _root_.mul_inv_rev,hsq,inv_mul_cancel₀ h0]
  · change (Yᵀ*Z).trace = r
    have ht : (Yᵀ*Z).trace = r⁻¹ * g := by
      simp only [Y,transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,g]
    rw [ht,← hsq,← mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
