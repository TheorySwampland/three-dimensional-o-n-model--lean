module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Test.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-! Equal Gram matrices identify their real column spaces
isometrically. Extend this isometry by zero to obtain the polar
contraction, including for singular matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem match_real_gram {A B : Matrix I I ℝ} (h : Aᵀ * A = Bᵀ * B) :
    ∃ X : Matrix I I ℝ, ‖X‖ ≤ 1 ∧ X * A = B ∧ Xᵀ * B = A := by
  let e := Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
  let f := e A
  let g := e B
  have hgram : f.adjoint ∘L f = g.adjoint ∘L g := by
    rw [← conjTranspose_eq_transpose_of_trivial A,← conjTranspose_eq_transpose_of_trivial B,
      ← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose] at h
    have he := congrArg (fun D : Matrix I I ℝ => e D) h
    simp only [map_mul,map_star,ContinuousLinearMap.star_eq_adjoint] at he
    exact he
  have hn (x : EuclideanSpace ℝ I) : ‖g x‖ = ‖f x‖ := by
    rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
      ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,hgram]
  let V := f.toLinearMap.range
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let fr := f.toLinearMap.rangeRestrict
  have hfr : DenseRange fr := f.toLinearMap.surjective_rangeRestrict.denseRange
  have hbound (x : EuclideanSpace ℝ I) : ‖g.toLinearMap x‖ ≤ 1 * ‖fr x‖ :=
    (hn x).le.trans_eq (one_mul _).symm
  let J := g.toLinearMap.extendOfNorm fr
  let T := J.comp V.orthogonalProjectionOnto
  have hJ : ‖J‖ ≤ 1 := LinearMap.opNorm_extendOfNorm_le hfr zero_le_one hbound
  have hT : ‖T‖ ≤ 1 := (J.opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg J) V.orthogonalProjectionOnto_norm_le).trans hJ)
  have hf (x : EuclideanSpace ℝ I) : T (f x) = g x := by
    change J (V.orthogonalProjectionOnto (fr x).val) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearMap.extendOfNorm_eq hfr ⟨1,hbound⟩ x
  have hb (x : EuclideanSpace ℝ I) : T.adjoint (g x) = f x := by
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
    · have hT' : ‖T.adjoint‖ ≤ 1 := by
        rwa [LinearIsometryEquiv.norm_map]
      exact (T.adjoint.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hT').trans_eq (hn x))
    · rw [ContinuousLinearMap.adjoint_inner_left,hf,inner_self_eq_norm_sq,hn]
  let X := e.symm T
  have hX : e X = T := e.apply_symm_apply T
  have hnorm : ‖X‖ ≤ 1 := by
    change ‖e X‖ ≤ 1
    rwa [hX]
  have hX' : e Xᵀ = T.adjoint := by
    rw [← conjTranspose_eq_transpose_of_trivial X,← Matrix.star_eq_conjTranspose,map_star,hX,
      ContinuousLinearMap.star_eq_adjoint]
  refine ⟨X,hnorm, e.injective ?_, e.injective ?_⟩
  · rw [map_mul]
    change e X * f = g
    rw [hX]
    exact ContinuousLinearMap.ext hf
  · rw [map_mul]
    change e Xᵀ * g = f
    rw [hX']
    exact ContinuousLinearMap.ext hb

theorem polar (A : Matrix I I ℝ) :
    ∃ X : Matrix I I ℝ, ‖X‖ ≤ 1 ∧
      X * CFC.sqrt (Aᵀ * A) = A ∧ Xᵀ * A = CFC.sqrt (Aᵀ * A) :=
  match_real_gram (sqrt_gram A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
