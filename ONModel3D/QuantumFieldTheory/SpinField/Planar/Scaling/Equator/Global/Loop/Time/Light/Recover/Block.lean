module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Cut

/-! # Removing the auxiliary rows of a matched pair of matrices -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator

variable {I F : Type*} [Fintype I] [Fintype F]
    [DecidableEq I] [DecidableEq F]

theorem block_error {Z : Matrix (I ⊕ F) (I ⊕ F) ℂ} (hz : ‖Z‖ ≤ 1)
    {A B : Matrix I F ℂ} {S T : Matrix F F ℂ}
    (h : Z * fromRows A S = fromRows B T) :
    ‖Wave.embed (Z.submatrix Sum.inl Sum.inl * A - B)‖ ^ 2 ≤ (Sᴴ*S).trace.re := by
  have he : Z.submatrix Sum.inl Sum.inl * A + Z.submatrix Sum.inl Sum.inr * S = B := by
    ext i j
    simpa only [Matrix.mul_apply,Fintype.sum_sum_type,fromRows_apply_inl,fromRows_apply_inr,
      Matrix.add_apply,submatrix_apply] using
      congrArg (fun W => W (Sum.inl i) j) h
  have hn : ‖Z.submatrix Sum.inl Sum.inr‖ ≤ 1 :=
    (cut_le Z Sum.inl_injective Sum.inr_injective).trans hz
  rw [← he,sub_add_cancel_left,show Wave.embed (-(Z.submatrix Sum.inl Sum.inr * S)) =
    -Wave.embed (Z.submatrix Sum.inl Sum.inr * S) from rfl,norm_neg,← norm_embed_sq]
  exact norm_columns hn S

theorem matched_error {Z : Matrix (I ⊕ F) (I ⊕ F) ℂ} (hz : ‖Z‖ ≤ 1)
    {A B : Matrix I F ℂ} {S T : Matrix F F ℂ}
    (h : Z * fromRows A S = fromRows B T) (h' : Zᴴ * fromRows B T = fromRows A S) :
    ∃ X : Matrix I I ℂ, ‖X‖ ≤ 1 ∧
      ‖Wave.embed (X * A - B)‖ ^ 2 + ‖Wave.embed (Xᴴ * B - A)‖ ^ 2 ≤
        ((Sᴴ*S).trace + (Tᴴ*T).trace).re := by
  refine ⟨Z.submatrix Sum.inl Sum.inl,(cut_le Z Sum.inl_injective Sum.inl_injective).trans hz,?_⟩
  rw [Complex.add_re]
  exact add_le_add (block_error hz h) (block_error ((l2_opNorm_conjTranspose Z).trans_le hz) h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
