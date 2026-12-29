module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi

/-! # Weighted transfer paths with two fixed endpoints -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Each path contributes its weight to the entry indexed by its endpoints. -/
def openPath (K : Matrix I I ℂ) (h : ℕ) (f : (Fin (h+1) → I) → ℂ) : Matrix I I ℂ :=
  ∑ x : Fin (h+1) → I, Matrix.single (x 0) (x (Fin.last h))
    ((∏ d : Fin h, K (x d.castSucc) (x d.succ)) * f x)

theorem openPath_apply (K : Matrix I I ℂ) (h : ℕ) (f : (Fin (h+1) → I) → ℂ) (i j : I) :
    openPath K h f i j = ∑ x : Fin (h+1) → I,
      if x 0 = i ∧ x (Fin.last h) = j then (∏ d : Fin h, K (x d.castSucc) (x d.succ)) * f x else 0 := by
  simp only [openPath, Matrix.sum_apply, Matrix.single_apply]

private theorem mul_single_mul_apply (G H : Matrix I I ℂ) (a b i j : I) (z : ℂ) :
    (G * Matrix.single i j z * H) a b = G a i * z * H j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [Matrix.mul_single_apply_same]
  · intro k _ hk
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]

theorem openPath_mul_apply (G H K : Matrix I I ℂ) (h : ℕ)
    (f : (Fin (h+1) → I) → ℂ) (a b : I) :
    (G * openPath K h f * H) a b =
      ∑ x : Fin (h+1) → I, G a (x 0) * ((∏ d : Fin h, K (x d.castSucc) (x d.succ)) * f x) *
        H (x (Fin.last h)) b := by
  simp only [openPath, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply, mul_single_mul_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
