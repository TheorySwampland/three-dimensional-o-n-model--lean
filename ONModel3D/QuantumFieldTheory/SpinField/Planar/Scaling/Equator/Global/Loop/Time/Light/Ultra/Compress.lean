module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Regular

/-! # Single compressions of bounded families -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set ContinuousLinearMap
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

theorem norm_compress (A : operators E) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ i in U, ‖A.val i‖ ≤ c) : ‖D.compress U A‖ ≤ c := by
  refine opNorm_le_bound _ hc fun x => ?_
  rw [D.compress_apply]
  exact ((D.regular U).norm_orthogonalProjectionOnto_apply_le _).trans
    (((operator U A).le_opNorm x.val).trans
      (mul_le_mul_of_nonneg_right (norm_operator U hc h) (norm_nonneg _)))

theorem compress_adjoint (A B : operators E)
    (h : ∀ᶠ i in U, B.val i = star (A.val i)) : D.compress U B = star (D.compress U A) := by
  rw [star_eq_adjoint,eq_adjoint_iff]
  intro x y
  rw [D.compress_apply,D.compress_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,operator_adjoint U h,
    star_eq_adjoint,adjoint_inner_left]

theorem compress_one (A : operators E) (h : ∀ᶠ i in U, A.val i = 1) : D.compress U A = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  rw [D.compress_apply,operator_one U h]
  exact (D.regular U).orthogonalProjectionOnto_mem_subspace_eq_self x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
