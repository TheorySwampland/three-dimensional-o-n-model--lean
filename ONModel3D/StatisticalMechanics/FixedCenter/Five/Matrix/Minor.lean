module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Tangent
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! Complementary principal minors of the transport derivative. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℝ} {L : Matrix ι ι ℝ}

/-- The derivative obtained by keeping the rows in `s` and replacing the others by identity rows. -/
def rowMix (s : Set ι) (L : Matrix ι ι ℝ) : Matrix ι ι ℝ := by
  classical
  exact Matrix.of fun i j => if i ∈ s then L i j else (1 : Matrix ι ι ℝ) i j

omit [Fintype ι] in
theorem rowMix_apply (s : Set ι) [DecidablePred (· ∈ s)] (L : Matrix ι ι ℝ) (i j : ι) :
    rowMix s L i j = if i ∈ s then L i j else (1 : Matrix ι ι ℝ) i j := by
  by_cases h : i ∈ s <;> simp [rowMix, h]

theorem rowMix_det_eq (s : Set ι) [Fintype s] (L : Matrix ι ι ℝ) :
    (rowMix s L).det = (L.submatrix (Subtype.val : s → ι) Subtype.val).det := by
  classical
  let e : s ≃ s.toFinset := Equiv.subtypeEquivRight fun i => (Set.mem_toFinset (s := s)).symm
  have h : rowMix s L = Matrix.of (s.toFinset.piecewise L.row (1 : Matrix ι ι ℝ).row) := by
    ext i j
    by_cases hi : i ∈ s <;> simp [rowMix, Finset.piecewise, hi]
  rw [h, det_piecewise_one_eq_submatrix_det,
    ← det_submatrix_equiv_self e (L.submatrix Subtype.val Subtype.val)]
  rfl

/-- Fischer's determinant inequality via the Schur complement. -/
theorem det_le_det_toBlocks {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hM : M.PosDef) :
    M.det ≤ M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  have hA : M.toBlocks₁₁.PosDef := hM.submatrix Sum.inl_injective
  have hD : M.toBlocks₂₂.PosDef := hM.submatrix Sum.inr_injective
  have hC : M.toBlocks₁₂ᴴ = M.toBlocks₂₁ := congrArg Matrix.toBlocks₂₁ hM.isHermitian.eq
  have he : fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ = M := by
    rw [hC, fromBlocks_toBlocks]
  let := hA.isUnit.invertible
  have hs := (PosDef.fromBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ hA).mp
    (he.symm ▸ hM.posSemidef)
  conv_lhs => rw [← he, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  apply mul_le_mul_of_nonneg_left _ hA.det_pos.le
  apply det_mono hs hD
  rw [sub_sub_cancel]
  exact hA.inv.posSemidef.conjTranspose_mul_mul_same _

private theorem det_le_rowMix_mul_compl_of_posDef (hL : L.PosDef) (s : Set ι) :
    L.det ≤ (rowMix s L).det * (rowMix sᶜ L).det := by
  classical
  let e := Equiv.sumCompl (fun i => i ∈ s)
  rw [← det_submatrix_equiv_self e L, rowMix_det_eq, rowMix_det_eq]
  exact det_le_det_toBlocks (hL.submatrix e.injective)

omit [Fintype ι] in
private theorem rowMix_diagonal (s : Set ι) [DecidablePred (· ∈ s)] (a : ι → ℝ) :
    rowMix s (diagonal a) = diagonal (fun i => if i ∈ s then a i else 1) := by
  ext i j
  by_cases hi : i ∈ s <;> simp [rowMix_apply, hi, Matrix.one_apply, diagonal_apply]

private theorem rowMix_diagonal_mul (s : Set ι) (a : ι → ℝ) (L : Matrix ι ι ℝ) :
    rowMix s (diagonal a * L) = rowMix s (diagonal a) * rowMix s L := by
  classical
  rw [rowMix_diagonal]
  ext i j
  by_cases hi : i ∈ s <;> simp [rowMix_apply, hi, diagonal_mul]

private theorem rowMix_diagonal_mul_compl (s : Set ι) (a : ι → ℝ) :
    rowMix s (diagonal a) * rowMix sᶜ (diagonal a) = diagonal a := by
  classical
  rw [rowMix_diagonal, rowMix_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem rowMix_det_pos (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) (s : Set ι) :
    0 < (rowMix s L).det := by
  classical
  have h : 0 < (rowMix s (diagonal a * L)).det := by
    rw [rowMix_det_eq]
    exact (hL.submatrix Subtype.coe_injective).det_pos
  rw [rowMix_diagonal_mul, det_mul, rowMix_diagonal] at h
  apply pos_of_mul_pos_right h
  exact (PosDef.diagonal (fun i => by split <;> simp [ha])).det_pos.le

theorem det_le_rowMix_mul_compl (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef) (s : Set ι) :
    L.det ≤ (rowMix s L).det * (rowMix sᶜ L).det := by
  have h := det_le_rowMix_mul_compl_of_posDef hL s
  rw [rowMix_diagonal_mul, rowMix_diagonal_mul, det_mul, det_mul, det_mul,
    mul_mul_mul_comm, ← det_mul (rowMix s (diagonal a)), rowMix_diagonal_mul_compl] at h
  exact le_of_mul_le_mul_left h (PosDef.diagonal ha).det_pos

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
