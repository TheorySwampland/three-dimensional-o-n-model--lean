module

public import ONModel3D.StatisticalMechanics.Cylinder.Definition.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! Coordinate formulas for the real rotation used by the cylinder.
The positive direction sends the first basis vector towards the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

theorem plane_first (h : i ≠ j) (t : ℝ) (x : Fin N → ℝ) :
    (plane i j t).mulVec x i = Real.cos t * x i - Real.sin t * x j := by
  have he (k : Fin N) : plane i j t i k =
      (if i = k then Real.cos t else 0) - (if j = k then Real.sin t else 0) := by
    by_cases hi : i = k
    · subst k; simp [plane, h.symm]
    by_cases hj : j = k
    · subst k; simp [plane, h]
    simp [plane, h, hi, Ne.symm hj, hj]
  simp only [Matrix.mulVec, dotProduct, he, sub_mul, ite_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq, mem_univ, ite_true]

theorem plane_second (h : i ≠ j) (t : ℝ) (x : Fin N → ℝ) :
    (plane i j t).mulVec x j = Real.sin t * x i + Real.cos t * x j := by
  have he (k : Fin N) : plane i j t j k =
      (if i = k then Real.sin t else 0) + (if j = k then Real.cos t else 0) := by
    by_cases hi : i = k
    · subst k; simp [plane, h.symm]
    by_cases hj : j = k
    · subst k; simp [plane, h]
    simp [plane, h.symm, Ne.symm hi, hi, hj]
  simp only [Matrix.mulVec, dotProduct, he, add_mul, ite_mul, zero_mul, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true]

theorem plane_other {k : Fin N} (hi : k ≠ i) (hj : k ≠ j) (t : ℝ) (x : Fin N → ℝ) :
    (plane i j t).mulVec x k = x k := by
  simp [Matrix.mulVec, dotProduct, plane, hi, hj, ite_mul]

theorem plane_zero (i j : Fin N) : plane i j 0 = 1 := by
  ext k l
  simp [plane, Matrix.one_apply]

theorem plane_add (h : i ≠ j) (s t : ℝ) :
    plane i j (s+t) = plane i j s * plane i j t := by
  apply Matrix.mulVec_injective
  funext x k
  rw [← Matrix.mulVec_mulVec]
  by_cases hi : k = i
  · subst k
    rw [plane_first h, plane_first h, plane_first h, plane_second h, Real.cos_add, Real.sin_add]
    ring
  by_cases hj : k = j
  · subst k
    rw [plane_second h, plane_second h, plane_first h, plane_second h, Real.cos_add, Real.sin_add]
    ring
  rw [plane_other hi hj, plane_other hi hj, plane_other hi hj]

theorem plane_transpose (i j : Fin N) (t : ℝ) : (plane i j t)ᵀ = plane i j (-t) := by
  ext a b
  simp only [Matrix.transpose_apply, plane, Matrix.of_apply, Real.cos_neg, Real.sin_neg, neg_neg]
  by_cases hab : a = b
  · subst b; simp
  simp only [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
  split_ifs <;> first | rfl | grind

theorem plane_swap (i j : Fin N) (t : ℝ) : plane j i t = plane i j (-t) := by
  ext a b
  simp only [plane, Matrix.of_apply, Real.cos_neg, Real.sin_neg, neg_neg, or_comm]
  split_ifs <;> first | rfl | grind

theorem plane_mem (h : i ≠ j) (t : ℝ) : plane i j t ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, plane_transpose, ← plane_add h, add_neg_cancel, plane_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
