module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Spectrum.Definition

/-! # Projection onto the retained eigenspaces -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum

open Matrix Real UniqueCFT.Entropy
open scoped MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℝ}

theorem projection (hρ : ρ.PosSemidef) (L : ℝ) :
    ∃ P : Matrix I I ℝ, Pᵀ = P ∧ P*P = P ∧ P ≤ exp L • ρ ∧
      (ρ*(1-P)).trace = loss ρ hρ L := by
  let D := SSA.Resolution.spectral hρ
  let w (i : I) : ℝ := if D.val i < exp (-L) then 0 else 1
  let P := D.U * diagonal w * D.Uᵀ
  have hd : D.Uᵀ * P * D.U = diagonal w := by
    simp only [P, Matrix.mul_assoc, D.left, Matrix.mul_one]
    rw [← Matrix.mul_assoc, D.left, Matrix.one_mul]
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · rw [show P = D.U * diagonal w * D.Uᵀ from rfl, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, ← Matrix.mul_assoc]
  · unfold P
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc D.Uᵀ D.U, D.left, Matrix.one_mul]
    rw [← Matrix.mul_assoc (diagonal w), diagonal_mul_diagonal]
    have h : (fun i => w i * w i) = w := by
      funext i
      unfold w
      split <;> simp
    rw [h]
  · have hv (i) : 0 ≤ (exp L • D.val - w) i := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w]
      split_ifs with h
      · rw [sub_zero]
        exact mul_nonneg (exp_pos _).le (D.nonneg i)
      refine sub_nonneg.mpr ?_
      have he := le_of_not_gt h
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)] at he
      rwa [mul_comm] at he
    rw [← sub_nonneg]
    have hh : exp L • ρ - P = D.U * diagonal (exp L • D.val - w) * D.Uᵀ := by
      conv_lhs => arg 1; arg 2; rw [D.factor]
      rw [show exp L • D.val - w = fun i => (exp L • D.val) i - w i from rfl,
        ← diagonal_sub, diagonal_smul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hh, ← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_diagonal_iff.mpr hv).mul_mul_conjTranspose_same D.U |>.nonneg
  rw [D.trace_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hd, D.left]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.sub_apply, one_apply_eq, diagonal_apply_eq, w]
  split_ifs <;> simp [D]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum
end
