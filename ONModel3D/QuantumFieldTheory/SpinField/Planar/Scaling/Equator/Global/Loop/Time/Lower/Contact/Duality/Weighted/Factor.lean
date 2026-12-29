module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Weighted.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Support.Conjugate

/-! The exterior term factors through the paired half-space matrices. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Weighted

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

private def pairTerm {J S : Type*} (U : Matrix S S ℝ) (N : S → Matrix J J ℂ) (a : S × S) :
    Matrix (J × J) (J × J) ℂ :=
  (U a.1 a.2 : ℂ) • (N a.1 ⊗ₖ (N a.2).map (starRingEnd ℂ))

theorem outer_pair_eq {J S : Type*} [Fintype J] [Fintype S]
    (U : Matrix S S ℝ) (N : S → Matrix J J ℂ) (Y : Matrix J J ℂ) :
    paired (U ⊗ₖ U) (fun a : S × S => N a.1 * Y * (N a.2)ᴴ) =
      paired U N * (Y ⊗ₖ Y.map (starRingEnd ℂ)) * (paired U N)ᴴ := by
  let D := Y ⊗ₖ Y.map (starRingEnd ℂ)
  have hterm (a b : S × S) :
      Complex.ofReal ((U ⊗ₖ U) a b) •
        ((N a.1 * Y * (N a.2)ᴴ) ⊗ₖ ((N b.1 * Y * (N b.2)ᴴ).map (starRingEnd ℂ))) =
      pairTerm U N (a.1,b.1) * D * (pairTerm U N (a.2,b.2))ᴴ := by
    have hconj (A : Matrix J J ℂ) :
        Aᴴ.map (starRingEnd ℂ) = (A.map (starRingEnd ℂ))ᴴ :=
      Matrix.conjTranspose_map _ (fun _ => rfl)
    obtain ⟨a₁,a₂⟩ := a
    obtain ⟨b₁,b₂⟩ := b
    simp only [D, pairTerm, Matrix.kronecker_apply, Complex.ofReal_mul, Matrix.map_mul, hconj,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker, Complex.star_def, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_kronecker_mul]
    rw [mul_comm (U a₂ b₂ : ℂ)]
  have hsum : paired U N = ∑ a : S × S, pairTerm U N a := by
    rw [Fintype.sum_prod_type]
    rfl
  calc
    _ = ∑ a : S × S, ∑ b : S × S, pairTerm U N (a.1,b.1) * D * (pairTerm U N (a.2,b.2))ᴴ := by
      unfold paired
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
    _ = ∑ a : S × S, ∑ b : S × S, pairTerm U N a * D * (pairTerm U N b)ᴴ := by
      let f (z : (S × S) × (S × S)) := pairTerm U N z.1 * D * (pairTerm U N z.2)ᴴ
      let e := Equiv.prodProdProdComm S S S S
      calc
        _ = ∑ z, f (e z) := (Fintype.sum_prod_type (fun z => f (e z))).symm
        _ = ∑ z, f z := Equiv.sum_comp e f
        _ = _ := Fintype.sum_prod_type f
    _ = _ := by
      simp only [D, hsum, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem norm_tensorRight {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix I I ℂ) : ‖X ⊗ₖ (1 : Matrix J J ℂ)‖ ≤ ‖X‖ := by
  rcases isEmpty_or_nonempty J with h | h
  · let := h
    rw [show X ⊗ₖ (1 : Matrix J J ℂ) = 0 from Subsingleton.elim _ _, norm_zero]
    exact norm_nonneg _
  · exact (NonUnitalStarAlgHom.norm_map (Light.Edge.tensorRight I J)
      (Light.Edge.tensorRight_injective I J (Classical.choice h)) X).le

private theorem norm_tensor {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : Matrix I I ℂ) (Y : Matrix J J ℂ) : ‖X ⊗ₖ Y‖ ≤ ‖X‖ * ‖Y‖ := by
  have hrev : ‖(1 : Matrix I I ℂ) ⊗ₖ Y‖ ≤ ‖Y‖ := by
    let e := Equiv.prodComm I J
    let Z := Y ⊗ₖ (1 : Matrix I I ℂ)
    have he : Z.submatrix e e = (1 : Matrix I I ℂ) ⊗ₖ Y := by
      ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
      simp only [Z, e, Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Matrix.kronecker_apply, mul_comm]
    rw [← he]
    have hn : ‖Z.submatrix e e‖ = ‖Z‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Light.Wave.conjugate_reindex]
      exact (StarAlgEquiv.norm_map _ _).trans (Matrix.l2_opNorm_toEuclideanCLM Z)
    exact hn.le.trans (norm_tensorRight Y)
  rw [← show (X ⊗ₖ (1 : Matrix J J ℂ)) * ((1 : Matrix I I ℂ) ⊗ₖ Y) = X ⊗ₖ Y by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]]
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (norm_tensorRight X) hrev (norm_nonneg _) (norm_nonneg _))

theorem outer_pair_bound {J S : Type*} [Fintype J] [Fintype S] [DecidableEq J]
    (U : Matrix S S ℝ) (N : S → Matrix J J ℂ) (Y : Matrix J J ℂ) (hY : ‖Y‖ ≤ 1) :
    ‖paired (U ⊗ₖ U) (fun a : S × S => N a.1 * Y * (N a.2)ᴴ)‖ ≤
      ‖paired U N * (paired U N)ᴴ‖ := by
  let V := paired U N
  let D := Y ⊗ₖ Y.map (starRingEnd ℂ)
  have hconj : ‖Y.map (starRingEnd ℂ)‖ = ‖Y‖ :=
    Recovery.Plane.Sheet.Mirror.Support.norm_conjugateMatrix (Equiv.refl J) Y
  have hD : ‖D‖ ≤ 1 :=
    (norm_tensor Y _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hY).trans (hconj.le.trans hY))
  have hV := Matrix.l2_opNorm_conjTranspose_mul_self Vᴴ
  rw [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at hV
  rw [outer_pair_eq]
  calc
    ‖V * D * Vᴴ‖ ≤ ‖V * D‖ * ‖Vᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖V‖ * ‖V‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      exact mul_le_mul_of_nonneg_right
        ((Matrix.l2_opNorm_mul V D).trans (mul_le_of_le_one_right (norm_nonneg _) hD)) (norm_nonneg _)
    _ = ‖V * Vᴴ‖ := hV.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Weighted
end
