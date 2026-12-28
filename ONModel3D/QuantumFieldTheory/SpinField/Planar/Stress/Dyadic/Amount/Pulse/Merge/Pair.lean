module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Abel

/-!
# Independent complements of two partial Gaussian readings
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Merge


open Matrix

variable {I K L : Type} [Fintype I] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L]

omit [DecidableEq K] in
private theorem remaining [DecidableEq I] (U : Matrix K I ℝ)
    (hU : ∀ i j, i ≠ j → (Uᵀ * U) i j = 0)
    (hu : ∀ i, (Uᵀ * U) i i ≤ 1) :
    ∃ D : Matrix I I ℝ, D * Dᵀ = 1 - Uᵀ * U := by
  refine ⟨diagonal (fun i => Real.sqrt (1 - (Uᵀ * U) i i)), ?_⟩
  rw [diagonal_transpose, diagonal_mul_diagonal]
  ext i j
  rw [Matrix.sub_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, ite_eq_left rfl, ← sq, Real.sq_sqrt (sub_nonneg.mpr (hu i))]
  · rw [diagonal_apply_ne _ hij, ite_eq_right hij, hU i j hij, sub_zero]

private theorem tail (U : Matrix K I ℝ)
    (hU : ∀ i j, i ≠ j → (Uᵀ * U) i j = 0)
    (hu : ∀ i, (Uᵀ * U) i i ≤ 1) :
    ∃ B : Matrix K (K ⊕ I) ℝ, U * Uᵀ + B * Bᵀ = 1 := by
  classical
  obtain ⟨D,hD⟩ := remaining U hU hu
  have hd : (U * D) * (U * D)ᵀ = U * Uᵀ - (U * Uᵀ) * (U * Uᵀ) := by
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U D Dᵀ, hD,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨fromCols (1 - U * Uᵀ) (U * D),?_⟩
  rw [transpose_fromCols, fromCols_mul_fromRows, transpose_sub, transpose_one,
    transpose_mul, transpose_transpose, hd, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one]
  abel


/-- Complete both observation maps on a common Gaussian space.
The columns added for the two complements are disjoint. -/
theorem pair (U : Matrix K I ℝ) (V : Matrix L I ℝ)
    (hU : ∀ i j, i ≠ j → (Uᵀ * U) i j = 0)
    (hV : ∀ i j, i ≠ j → (Vᵀ * V) i j = 0)
    (hu : ∀ i, (Uᵀ * U) i i ≤ 1) (hv : ∀ i, (Vᵀ * V) i i ≤ 1) (h : U * Vᵀ = 0) :
    ∃ (M : Matrix K (I ⊕ ((K ⊕ I) ⊕ (L ⊕ I))) ℝ)
      (N : Matrix L (I ⊕ ((K ⊕ I) ⊕ (L ⊕ I))) ℝ),
      M * Mᵀ = 1 ∧ N * Nᵀ = 1 ∧ M * Nᵀ = 0 ∧
      (∀ k i, M k (.inl i) = U k i) ∧ (∀ l i, N l (.inl i) = V l i) ∧
      (∀ k b, M k (.inr (.inr b)) = 0) ∧ (∀ l a, N l (.inr (.inl a)) = 0) := by
  obtain ⟨B,hB⟩ := tail U hU hu
  obtain ⟨C,hC⟩ := tail V hV hv
  refine ⟨fromCols U (fromCols B 0), fromCols V (fromCols 0 C), ?_,?_,?_,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [transpose_fromCols, fromCols_mul_fromRows, transpose_fromCols, fromCols_mul_fromRows,
      Matrix.zero_mul, add_zero, hB]
  · rw [transpose_fromCols, fromCols_mul_fromRows, transpose_fromCols, fromCols_mul_fromRows,
      Matrix.zero_mul, zero_add, hC]
  · rw [transpose_fromCols, fromCols_mul_fromRows, transpose_fromCols, fromCols_mul_fromRows,
      h, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Merge
end
