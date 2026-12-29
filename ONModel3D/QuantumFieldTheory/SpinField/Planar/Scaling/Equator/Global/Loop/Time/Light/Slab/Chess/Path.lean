module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Gram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn

/-! # Edge ratios in an open transfer path -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix

variable {I : Type*} [Fintype I]

private theorem sum_cons {h : ℕ} (g : (Fin (h+1) → I) → Matrix I I ℂ) :
    (∑ x, g x) = ∑ a : I, ∑ y : Fin h → I, g (Fin.cons a y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (h+1) => I)).sum_comp g, Fintype.sum_prod_type]
  rfl

variable [DecidableEq I]

private theorem mul_single_sum (M : Matrix I I ℂ) (i j : I) (z : ℂ) :
    (∑ a : I, Matrix.single a j (M a i * z)) = M * Matrix.single i j z := by
  ext a b
  by_cases h : b = j
  · subst b
    rw [Matrix.mul_single_apply_same]
    simp [Matrix.sum_apply, Matrix.single_apply]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Matrix.sum_apply, Ne.symm h]

private theorem path_list (h : ℕ) (B : Fin h → Matrix I I ℂ) :
    (∑ x : Fin (h+1) → I, Matrix.single (x 0) (x (Fin.last h))
      (∏ d : Fin h, B d (x d.castSucc) (x d.succ))) = (List.ofFn B).prod := by
  induction h with
  | zero =>
    simp only [sum_cons, Fintype.sum_unique, Fin.last_zero, Fin.cons_zero, Fintype.prod_empty,
      List.ofFn_zero, List.prod_nil, Matrix.sum_single_one]
  | succ h ih =>
    rw [List.ofFn_succ, List.prod_cons, ← ih (fun d => B d.succ), Finset.mul_sum, sum_cons, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_single_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← Fin.succ_last, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ,
      Fin.castSucc_zero, Fin.castSucc_succ]

/-- Multiplying by the product of edge ratios replaces the original kernel at
each step by the corresponding matrix in the ordered product. -/
theorem openPath_ratio (K : Matrix I I ℂ) (h : ℕ) (f : (Fin (h+1) → I) → ℂ)
    (B : Fin h → Matrix I I ℂ) (hK : ∀ i j, K i j ≠ 0)
    (hRatio : ∀ x, f x = ∏ i : Fin h, B i (x i.castSucc) (x i.succ) / K (x i.castSucc) (x i.succ)) :
    openPath K h f = (List.ofFn B).prod := by
  rw [openPath, ← path_list h B]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [hRatio x, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun d _ => ?_
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hK _ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
