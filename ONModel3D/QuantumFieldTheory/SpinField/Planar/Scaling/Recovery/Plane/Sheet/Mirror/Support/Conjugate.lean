module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region

/-! Relabeling a complex conjugate matrix preserves its Euclidean
operator norm. Coordinate conjugation is an isometry of the vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {I J : Type*}

def conjugateMatrix (e : I ≃ J) (M : Matrix I I ℂ) : Matrix J J ℂ :=
  Matrix.reindex e e (M.map conj)

theorem conjugateMatrix_apply (e : I ≃ J) (M : Matrix I I ℂ) (i j : I) :
    conjugateMatrix e M (e i) (e j) = conj (M i j) := by
  simp only [conjugateMatrix,Matrix.reindex_apply,Matrix.submatrix_apply,
    Matrix.map_apply,Equiv.symm_apply_apply]

private def conjugateVector (v : EuclideanSpace ℂ I) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => conj (v.ofLp i))

variable [Fintype I] in
private theorem norm_conjugateVector (v : EuclideanSpace ℂ I) :
    ‖conjugateVector v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq (conjugateVector v),EuclideanSpace.norm_eq v]
  apply congrArg Real.sqrt
  exact Finset.sum_congr rfl fun i _ => by
    change ‖conj (v.ofLp i)‖^2 = ‖v.ofLp i‖^2
    rw [Complex.norm_conj]

private theorem conjugateVector_twice (v : EuclideanSpace ℂ I) :
    conjugateVector (conjugateVector v) = v := by
  ext i
  change conj (conj (v.ofLp i)) = v.ofLp i
  exact star_star _

variable [Fintype I] [DecidableEq I]

private theorem conjugate_action (M : Matrix I I ℂ) (v : EuclideanSpace ℂ I) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (M.map conj) (conjugateVector v) =
      conjugateVector (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) M v) := by
  ext i
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) (M.map conj) (conjugateVector v)).ofLp i =
    conj ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) M v).ofLp i)
  rw [Matrix.ofLp_toEuclideanCLM,Matrix.ofLp_toEuclideanCLM]
  exact (RingHom.map_mulVec (starRingEnd ℂ) M v.ofLp i).symm

private theorem norm_map_conj_le (M : Matrix I I ℂ) : ‖M.map conj‖ ≤ ‖M‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (M.map conj)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hv := conjugate_action M (conjugateVector v)
  rw [conjugateVector_twice] at hv
  rw [hv,norm_conjugateVector]
  simpa only [Matrix.l2_opNorm_toEuclideanCLM,norm_conjugateVector] using
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := I) M).le_opNorm (conjugateVector v)

variable [Fintype J] [DecidableEq J] in
theorem norm_conjugateMatrix (e : I ≃ J) (M : Matrix I I ℂ) :
    ‖conjugateMatrix e M‖ = ‖M‖ := by
  rw [conjugateMatrix,Scaling.Equator.Contact.Outer.Multiply.norm_reindex]
  refine le_antisymm (norm_map_conj_le M) ?_
  have he : (M.map conj).map conj = M := by
    ext i j
    exact star_star _
  simpa only [he] using norm_map_conj_le (M.map conj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Support
end
