module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Bracket
public import UniqueCFT.Entropy.Mutual.Plane

/-! A square-root realization of the joint state converts the
weighted trace to a Hilbert-Schmidt pairing. The same realization
also reads either marginal by testing the unused leg with the identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift

open UniqueCFT.Entropy Matrix MeasureTheory
open scoped Kronecker

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

def pairing (u v : Matrix I K ℂ) : ℂ := (uᴴ * v).trace

theorem wave {ρ : Matrix I I ℝ} (W : Matrix I K ℝ) (hw : ρ = W * Wᵀ)
    (X Y : Matrix I I ℂ) :
    expect ρ (star X * Y) = pairing (X * W.map Complex.ofReal) (Y * W.map Complex.ofReal) := by
  have he : ρ.map Complex.ofReal = W.map Complex.ofReal * (W.map Complex.ofReal)ᴴ := by
    ext i j
    simp only [hw,Matrix.map_apply,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.conjTranspose_apply,Complex.ofReal_sum,Complex.ofReal_mul,Complex.star_def,Complex.conj_ofReal]
  rw [expect,he,pairing,conjTranspose_mul,Matrix.star_eq_conjTranspose,Matrix.mul_assoc,
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem left [DecidableEq J] (ρ : Matrix (I × J) (I × J) ℝ) (X : Matrix I I ℂ) :
    expect (traceRight ρ) X = expect ρ (X ⊗ₖ (1 : Matrix J J ℂ)) := by
  symm
  simp only [expect,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,traceRight_apply,Matrix.map_apply,
    Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp [mul_ite]

theorem right [DecidableEq I] (ρ : Matrix (I × J) (I × J) ℝ) (Y : Matrix J J ℂ) :
    expect (traceLeft ρ) Y = expect ρ ((1 : Matrix I I ℂ) ⊗ₖ Y) := by
  symm
  simp only [expect,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kroneckerMap_apply,Matrix.one_apply,traceLeft_apply,Matrix.map_apply,
    Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp [ite_mul,mul_ite]
  rw [Finset.sum_comm]

theorem reindexed {α : Type*} [DecidableEq α] (μ : ProbabilityMeasure (α → Bool))
    (U : Finset α) {s t : Finset α} (hd : Disjoint s t) :
    ∃ W : Matrix (Pattern s × Pattern t) (Pattern (U \ (s ∪ t))) ℝ,
      Mutual.finiteJoint μ U hd = W * Wᵀ := by
  refine ⟨(amplitude μ (s ∪ t) (U \ (s ∪ t))).submatrix (split hd rfl).symm id,?_⟩
  ext i j
  simp only [Mutual.finiteJoint,reindex_apply,submatrix_apply,reduction,
    conjTranspose_eq_transpose_of_trivial,Matrix.mul_apply,Matrix.transpose_apply,id_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Lift
end
