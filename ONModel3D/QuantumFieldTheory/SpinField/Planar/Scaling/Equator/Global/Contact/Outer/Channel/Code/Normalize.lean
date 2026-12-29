module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Code.Measured

/-! The trace of a label block is the mass of its classical record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel

open Matrix
open scoped MatrixOrder

variable {I J U V Z : Type} [Fintype I] [Fintype J] [Fintype Z]
  [DecidableEq I] [DecidableEq J]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem labelGram_positive (S : Matrix ((I × U) × (J × V)) Z ℝ) (uv : U × V) :
    (labelGram S uv).PosSemidef := by
  rw [labelGram, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose _

omit [DecidableEq I] [DecidableEq J] in
theorem trace_labelGram {S : Matrix ((I × U) × (J × V)) Z ℝ}
    (hS : ∀ ij z, 0 ≤ S ij z) (uv : U × V) :
    (labelGram S uv).trace = ∑ z, ∑ ij : I × J, S ((ij.1,uv.1),(ij.2,uv.2)) z := by
  simp only [labelGram, trace, diag_apply, Matrix.mul_apply, transpose_apply, labelAmplitude,
    of_apply, Real.mul_self_sqrt (hS _ _)]
  exact Finset.sum_comm

theorem normalize_labelGram [Nonempty I] [Nonempty J]
    {S : Matrix ((I × U) × (J × V)) Z ℝ} (hS : ∀ ij z, 0 ≤ S ij z) :
    ∃ H : U × V → Matrix (I × J) (I × J) ℝ,
      (∀ uv, (H uv).PosSemidef) ∧ (∀ uv, (H uv).trace = 1) ∧
      ∀ uv, labelGram S uv = (∑ z, ∑ ij : I × J, S ((ij.1,uv.1),(ij.2,uv.2)) z) • H uv := by
  let e := Classical.arbitrary (I × J)
  let Q := diagonal (fun i => if i = e then (1 : ℝ) else 0)
  have hQ : Q.PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => by split_ifs <;> simp
  have hQt : Q.trace = 1 := by simp [Q, Matrix.trace]
  let p (uv : U × V) := (labelGram S uv).trace
  let H (uv : U × V) := if p uv = 0 then Q else (p uv)⁻¹ • labelGram S uv
  refine ⟨H,?_,?_,?_⟩
  · intro uv
    have h := labelGram_positive S uv
    dsimp only [H]
    split_ifs with hz
    · exact hQ
    · exact h.smul (inv_nonneg.mpr h.trace_nonneg)
  · intro uv
    dsimp only [H]
    split_ifs with hz
    · exact hQt
    · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ hz]
  · intro uv
    rw [← trace_labelGram hS uv]
    change _ = p uv • H uv
    dsimp only [H]
    split_ifs with hz
    · rw [hz, zero_smul]
      exact (labelGram_positive S uv).trace_eq_zero_iff.mp hz
    · rw [smul_smul, mul_inv_cancel₀ hz, one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Channel
end
