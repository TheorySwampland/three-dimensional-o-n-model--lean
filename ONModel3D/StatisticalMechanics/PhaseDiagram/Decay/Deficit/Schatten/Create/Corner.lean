module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Create.Block
public import Mathlib.Analysis.Matrix.Order

/-! The corner of a positive matrix on a direct sum, positive/creation.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix

variable {r X Y τ : Type} [Fintype r] [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

/-- The Hölder inequality for a product in terms of the two Gram matrices. -/
theorem norm_gram_mul_le [DecidableEq r] (U : Matrix r X ℝ) (V : Matrix r Y ℝ) :
    norm 4 (Uᵀ * V) ^ 2 ≤ norm 4 (Uᵀ * U) * norm 4 (Vᵀ * V) := by
  have h := pow_le_pow_left₀ (norm_nonneg _ _) (norm_mul_le (p := 8) (q := 8) (r := 4)
    (by norm_num) (by norm_num) (by norm_num) Uᵀ V) 2
  rw [norm_transpose (by norm_num), mul_pow] at h
  rw [norm_transpose_mul_self (by norm_num), norm_transpose_mul_self (by norm_num)]
  norm_num at h ⊢
  exact h

open scoped MatrixOrder in
/-- The two factors of a positive matrix on a direct sum. -/
theorem exists_corner {A : Matrix (Y ⊕ X) (Y ⊕ X) ℝ} (hA : A.PosSemidef) :
    ∃ (U : Matrix (Y ⊕ X) X ℝ) (V : Matrix (Y ⊕ X) Y ℝ), A.toBlocks₂₂ = Uᵀ * U ∧
      A.toBlocks₁₁ = Vᵀ * V ∧ A.toBlocks₂₁ = Uᵀ * V := by
  obtain ⟨W, hW⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  refine ⟨Matrix.of fun k x => W k (Sum.inr x), Matrix.of fun k y => W k (Sum.inl y), ?_, ?_, ?_⟩
  all_goals
    ext x y
    simp [hW, toBlocks₂₂, toBlocks₁₁, toBlocks₂₁, Matrix.mul_apply, star_eq_conjTranspose]

/-- positive/creation.md (1), the whole corner. -/
theorem norm_corner_le {A : Matrix (Y ⊕ X) (Y ⊕ X) ℝ} (hA : A.PosSemidef)
    {CX : Matrix X X ℝ} {CY : Matrix Y Y ℝ} (hX : Below A.toBlocks₂₂ CX)
    (hY : Below A.toBlocks₁₁ CY) :
    norm 4 A.toBlocks₂₁ ^ 2 ≤ norm 4 CX * norm 4 CY := by
  obtain ⟨U, V, h2, h1, h3⟩ := exists_corner hA
  rw [h2] at hX; rw [h1] at hY; rw [h3]
  refine (norm_gram_mul_le U V).trans ?_
  exact mul_le_mul (norm_mono (by norm_num) (posSemidef_conjTranspose_mul_self U) hX)
    (norm_mono (by norm_num) (posSemidef_conjTranspose_mul_self V) hY)
    (norm_nonneg _ _) (norm_nonneg _ _)

variable [DecidableEq τ]

/-- The order passes to a diagonal block. -/
theorem Below.part {A B : Matrix X X ℝ} (h : Below A B) (l : X → τ) (t : τ) :
    Below (rowPart l t (columnPart l t A)) (rowPart l t (columnPart l t B)) := by
  have e : rowPart l t (columnPart l t B) - rowPart l t (columnPart l t A) =
      (diagonal fun x => if l x = t then (1 : ℝ) else 0)ᴴ * (B - A) *
        diagonal fun x => if l x = t then (1 : ℝ) else 0 := by
    ext x y
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    by_cases hx : l x = t <;> by_cases hy : l y = t <;>
      simp [rowPart_apply, columnPart_apply, hx, hy]
  rw [Below, e]
  exact h.conjTranspose_mul_mul_same _

omit [Fintype X] [DecidableEq X] in
theorem gram_columnPart (l : X → τ) (t : τ) (U : Matrix r X ℝ) :
    (columnPart l t U)ᵀ * columnPart l t U = rowPart l t (columnPart l t (Uᵀ * U)) := by
  rw [transpose_columnPart, rowPart_mul, mul_columnPart]

/-- positive/creation.md (1), a block of rows. -/
theorem norm_corner_row_le {A : Matrix (Y ⊕ X) (Y ⊕ X) ℝ} (hA : A.PosSemidef)
    {CX : Matrix X X ℝ} {CY : Matrix Y Y ℝ} (hX : Below A.toBlocks₂₂ CX)
    (hY : Below A.toBlocks₁₁ CY) (l : X → τ) (t : τ) :
    norm 4 (rowPart l t A.toBlocks₂₁) ^ 2 ≤
      norm 4 (rowPart l t (columnPart l t CX)) * norm 4 CY := by
  obtain ⟨U, V, h2, h1, h3⟩ := exists_corner hA
  rw [h2] at hX; rw [h1] at hY
  rw [h3, ← rowPart_mul, ← transpose_columnPart]
  have hX := hX.part l t
  rw [← gram_columnPart] at hX
  refine (norm_gram_mul_le _ V).trans ?_
  exact mul_le_mul (norm_mono (by norm_num) (posSemidef_conjTranspose_mul_self _) hX)
    (norm_mono (by norm_num) (posSemidef_conjTranspose_mul_self V) hY)
    (norm_nonneg _ _) (norm_nonneg _ _)

/-- positive/creation.md (1), a block of columns. -/
theorem norm_corner_column_le {A : Matrix (Y ⊕ X) (Y ⊕ X) ℝ} (hA : A.PosSemidef)
    {CX : Matrix X X ℝ} {CY : Matrix Y Y ℝ} (hX : Below A.toBlocks₂₂ CX)
    (hY : Below A.toBlocks₁₁ CY) (l : Y → τ) (t : τ) :
    norm 4 (columnPart l t A.toBlocks₂₁) ^ 2 ≤
      norm 4 CX * norm 4 (rowPart l t (columnPart l t CY)) := by
  obtain ⟨U, V, h2, h1, h3⟩ := exists_corner hA
  rw [h2] at hX; rw [h1] at hY
  rw [h3, ← mul_columnPart]
  have hY := hY.part l t
  rw [← gram_columnPart] at hY
  refine (norm_gram_mul_le U _).trans ?_
  exact mul_le_mul (norm_mono (by norm_num) (posSemidef_conjTranspose_mul_self U) hX)
    (norm_mono (by norm_num) (posSemidef_conjTranspose_mul_self _) hY)
    (norm_nonneg _ _) (norm_nonneg _ _)

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
/-- A bound by a block diagonal matrix gives the bounds of the two diagonal blocks. -/
theorem below_toBlock {A : Matrix (Y ⊕ X) (Y ⊕ X) ℝ} {CX : Matrix X X ℝ} {CY : Matrix Y Y ℝ}
    (h : Below A (fromBlocks CY 0 0 CX)) :
    Below A.toBlocks₂₂ CX ∧ Below A.toBlocks₁₁ CY :=
  ⟨h.submatrix Sum.inr, h.submatrix Sum.inl⟩

/-- The eighth powers of the block bounds in (1) are summable. -/
theorem sum_corner_pow_le [Fintype τ] (C : Matrix X X ℝ) (l : X → τ) {b : τ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ t, b t ^ 2 ≤ norm 4 (rowPart l t (columnPart l t C)) * c) :
    ∑ t, b t ^ 8 ≤ (norm 4 C * c) ^ 4 := by
  calc
    _ ≤ ∑ t, norm 4 (rowPart l t (columnPart l t C)) ^ 4 * c ^ 4 :=
      Finset.sum_le_sum fun t _ => by
        have := pow_le_pow_left₀ (sq_nonneg _) (h t) 4
        rwa [← pow_mul, mul_pow] at this
    _ ≤ _ := by
      rw [← Finset.sum_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (sum_part_four l l C) (pow_nonneg hc 4)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
