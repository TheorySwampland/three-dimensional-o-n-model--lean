module

public import UniqueCFT.Entropy.TypeI.Split
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Rank-one matrices from a Hilbert basis resolve the identity.
Their common commutant consists of scalar operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting

open InnerProductSpace UniqueCFT.Entropy.TypeI

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def matrixUnits (b : HilbertBasis ι ℂ H) : Units H ι where
  e i j := rankOne ℂ (b i) (b j)
  mul i j k := by
    ext x
    change rankOne ℂ (b i) (b j) (rankOne ℂ (b j) (b k) x) = rankOne ℂ (b i) (b k) x
    simp [rankOne_apply,inner_self_eq_norm_sq_to_K,b.orthonormal.1]
  zero i j k l h := by
    ext x
    change rankOne ℂ (b i) (b j) (rankOne ℂ (b k) (b l) x) = 0
    simp only [rankOne_apply,inner_smul_right,b.orthonormal.2 h,mul_zero,zero_smul]
  adj i j := by rw [ContinuousLinearMap.star_eq_adjoint,adjoint_rankOne]
  total x := by simpa only [HilbertBasis.repr_apply_apply,rankOne_apply] using b.hasSum_repr x

theorem matrix_apply (b : HilbertBasis ι ℂ H) (i j : ι) (x : H) :
    (matrixUnits b).e i j x = inner ℂ (b j) x • b i := rankOne_apply ..

theorem matrix_on_basis (b : HilbertBasis ι ℂ H) (i j : ι) : (matrixUnits b).e i j (b j) = b i := by
  rw [matrix_apply,inner_self_eq_norm_sq_to_K,b.orthonormal.1]
  simp

omit [CompleteSpace H] in
theorem hilbert_basis_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : HilbertBasis ι ℂ H) {a c : H →L[ℂ] F} (h : ∀ i, a (b i) = c (b i)) : a = c := by
  ext x
  have ha := (b.hasSum_repr x).mapL a
  have hc := (b.hasSum_repr x).mapL c
  simp only [map_smul,h] at ha hc
  exact ha.unique hc

theorem matrixInvariant_scalar (b : HilbertBasis ι ℂ H) (j : ι) {a : H →L[ℂ] H}
    (ha : (matrixUnits b).Invariant a) : ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  refine ⟨inner ℂ (b j) (a (b j)),hilbert_basis_ext b (fun i => ?_)⟩
  have h := DFunLike.congr_fun (ha i j).eq (b j)
  change a ((matrixUnits b).e i j (b j)) = (matrixUnits b).e i j (a (b j)) at h
  rw [matrix_on_basis,matrix_apply] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Splitting
end
