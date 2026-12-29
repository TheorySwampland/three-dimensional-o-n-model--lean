module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Weight
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Extend

/-! Real rectangular Gram factors give a fidelity lower bound
on the absolute overlap of the original amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix LinearMap
open scoped MatrixOrder Matrix.Norms.L2Operator

section Rectangular

variable {L M N : Type*} [Fintype L] [Fintype M] [Fintype N]
    [DecidableEq L] [DecidableEq M] [DecidableEq N]

private def realOp : Matrix M N ℝ ≃ₗ[ℝ] EuclideanSpace ℝ N →L[ℝ] EuclideanSpace ℝ M :=
  toEuclideanLin.trans toContinuousLinearMap

omit [DecidableEq L] in
private theorem realOp_mul (A : Matrix L M ℝ) (B : Matrix M N ℝ) :
    realOp (A*B) = (realOp A).comp (realOp B) := by
  apply ContinuousLinearMap.ext
  intro x
  change WithLp.toLp 2 ((A*B) *ᵥ x.ofLp) = WithLp.toLp 2 (A *ᵥ (B *ᵥ x.ofLp))
  rw [mulVec_mulVec]

private theorem realOp_adjoint (A : Matrix M N ℝ) :
    realOp Aᴴ = (realOp A).adjoint := by
  simp only [realOp,LinearEquiv.trans_apply,toEuclideanLin_conjTranspose_eq_adjoint,
    adjoint_toContinuousLinearMap]

end Rectangular

variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

set_option maxHeartbeats 600000 in
private theorem rectangular_polar (A : Matrix K I ℝ) :
    ∃ U : Matrix K I ℝ, ‖U‖ ≤ 1 ∧ U * CFC.sqrt (Aᵀ*A) = A := by
  let S := CFC.sqrt (Aᵀ*A)
  let f : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I := realOp S
  let g : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ K := realOp A
  have hgram : f.adjoint.comp f = g.adjoint.comp g := by
    have h : Sᵀ*S = Aᵀ*A := by
      rw [sqrt_symmetric]
      apply CFC.sqrt_mul_sqrt_self
      rw [← conjTranspose_eq_transpose_of_trivial A]
      exact (posSemidef_conjTranspose_mul_self A).nonneg
    rw [← conjTranspose_eq_transpose_of_trivial S,← conjTranspose_eq_transpose_of_trivial A] at h
    have he := congrArg (fun M : Matrix I I ℝ => realOp M) h
    simpa only [realOp_mul,realOp_adjoint] using he
  have hn (x : EuclideanSpace ℝ I) : ‖g x‖ = ‖f x‖ := by
    rw [ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,
      ContinuousLinearMap.apply_norm_eq_sqrt_inner_adjoint_left,hgram]
  let V := f.toLinearMap.range
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  let fr := f.toLinearMap.rangeRestrict
  have hfr : DenseRange fr := f.toLinearMap.surjective_rangeRestrict.denseRange
  have hbound (x : EuclideanSpace ℝ I) : ‖g.toLinearMap x‖ ≤ 1 * ‖fr x‖ :=
    (hn x).le.trans_eq (one_mul _).symm
  let E := g.toLinearMap.extendOfNorm fr
  let T := E.comp V.orthogonalProjectionOnto
  have hE : ‖E‖ ≤ 1 := opNorm_extendOfNorm_le hfr zero_le_one hbound
  have hT : ‖T‖ ≤ 1 := (E.opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg E) V.orthogonalProjectionOnto_norm_le).trans hE)
  have hf (x : EuclideanSpace ℝ I) : T (f x) = g x := by
    change E (V.orthogonalProjectionOnto (fr x).val) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact extendOfNorm_eq hfr ⟨1,hbound⟩ x
  let U := realOp.symm T
  have hU : realOp U = T := realOp.apply_symm_apply T
  refine ⟨U,?_,realOp.injective ?_⟩
  · change ‖realOp U‖ ≤ 1
    rwa [hU]
  · rw [realOp_mul,hU]
    exact ContinuousLinearMap.ext hf

theorem overlap (A B : Matrix K I ℝ)
    (_hA : (Aᵀ*A).trace = 1) (_hB : (Bᵀ*B).trace = 1) :
    |(Aᵀ*B).trace| ≤ fidelity (Aᵀ*A) (Bᵀ*B) := by
  let S := CFC.sqrt (Aᵀ*A)
  let T := CFC.sqrt (Bᵀ*B)
  obtain ⟨U,hU,hUA⟩ := rectangular_polar A
  obtain ⟨V,hV,hVB⟩ := rectangular_polar B
  have ht : (Aᵀ*B).trace = ((S*T)*(Vᵀ*U)).trace := calc
    _ = (Bᵀ*A).trace := by rw [← trace_transpose (Aᵀ*B),transpose_mul,transpose_transpose]
    _ = (T*((Vᵀ*U)*S)).trace := by
      rw [← hUA,← hVB,transpose_mul,sqrt_symmetric]
      simp only [S,T,Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_cycle',← Matrix.mul_assoc]
  have hV' : ‖Vᵀ‖ ≤ 1 := by
    rwa [← conjTranspose_eq_transpose_of_trivial V,l2_opNorm_conjTranspose]
  rw [ht]
  exact trace_test (S*T) (Vᵀ*U)
    ((l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg U) hV').trans hU))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
