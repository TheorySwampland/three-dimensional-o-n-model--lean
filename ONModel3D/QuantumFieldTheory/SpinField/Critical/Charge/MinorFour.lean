module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Spectral

/-! The one-positive-direction condition passes to principal restrictions.
A symmetric restriction of size four with zero trace has nonpositive
determinant, including the singular case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open Matrix
open scoped InnerProductSpace

variable {ι : Type} [Fintype ι] {A : Matrix ι ι ℝ}

theorem OnePositive.submatrix (hA : OnePositive A) {κ : Type} [Fintype κ]
    (u : κ → ι) : OnePositive (A.submatrix u u) := by
  classical
  apply hA.restrict (fun x => ∑ i, Pi.single (u i) (x i))
  intro x y
  rw [form,form,sum_dotProduct]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [single_dotProduct]
  congr 1
  change ((A.submatrix u u) i) ⬝ᵥ y = A (u i) ⬝ᵥ ∑ j, Pi.single (u j) (y j)
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun j _ => (dotProduct_single (A (u i)) (y j) (u j)).symm

theorem eigen_form [DecidableEq ι] (ha : A.IsHermitian) (i j : ι) :
    form A (ha.eigenvectorBasis i).ofLp (ha.eigenvectorBasis j).ofLp =
      ha.eigenvalues j * (if j = i then 1 else 0) := by
  have h := orthonormal_iff_ite.mp ha.eigenvectorBasis.orthonormal j i
  rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
  rw [form,ha.mulVec_eigenvectorBasis,dotProduct_smul,smul_eq_mul,h]

theorem OnePositive.other_nonpos [DecidableEq ι] (h : OnePositive A) (ha : A.IsHermitian)
    {i j : ι} (hi : 0 < ha.eigenvalues i) (hj : j ≠ i) : ha.eigenvalues j ≤ 0 := by
  have hp : 0 < form A (ha.eigenvectorBasis i).ofLp (ha.eigenvectorBasis i).ofLp := by
    simpa only [eigen_form,ite_true,mul_one] using hi
  have ht := h _ hp (ha.eigenvectorBasis j).ofLp
  simp only [eigen_form,hj,ite_false,ite_true,mul_zero,mul_one,zero_pow (by decide : 2 ≠ 0)] at ht
  exact nonpos_of_mul_nonpos_right ht hi

theorem OnePositive.det_nonpos_four {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h : OnePositive M) (hm : M.IsSymm) (ht : M.trace = 0) : M.det ≤ 0 := by
  have hs := Matrix.isHermitian_iff_isSymm.mpr hm
  rw [hs.det_eq_prod_eigenvalues]
  change (∏ i, hs.eigenvalues i) ≤ 0
  by_cases he : ∃ i, 0 < hs.eigenvalues i
  · obtain ⟨i,hi⟩ := he
    have hd : 0 ≤ ∏ j ∈ Finset.univ.erase i, (-1) * hs.eigenvalues j := by
      apply Finset.prod_nonneg
      intro j hj
      rw [neg_one_mul]
      exact neg_nonneg.mpr (h.other_nonpos hs hi (Finset.mem_erase.mp hj).1)
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin] at hd
    norm_num at hd
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact mul_nonpos_of_nonpos_of_nonneg hd hi.le
  · push Not at he
    rw [hs.trace_eq_sum_eigenvalues] at ht
    have he' := (Finset.sum_eq_zero_iff_of_nonpos
      (s := Finset.univ) (fun i _ => he i)).mp ht
    exact le_of_eq (Finset.prod_eq_zero (Finset.mem_univ 0) (he' 0 (Finset.mem_univ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
