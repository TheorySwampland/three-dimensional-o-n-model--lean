module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Update

/-! Independent averaging of site labels along a self-avoiding path,
ising-ii/random.md, lines 53–58, 86–91 and 110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {I A : Type} [DecidableEq I]

def fill (U : Finset I) (z : I → A) (v : ↥U → A) : I → A :=
  fun i => if hi : i ∈ U then v ⟨i, hi⟩ else z i

private def splitLabel {U : Finset I} {i : I} (hi : i ∈ U) :
    (↥U → A) ≃ A × (↥(U.erase i) → A) where
  toFun v := (v ⟨i,hi⟩, fun j => v ⟨j.val, Finset.mem_of_mem_erase j.property⟩)
  invFun p := fun j => fill (U.erase i) (fun _ => p.1) p.2 j.val
  left_inv v := by
    funext j
    by_cases he : j.val = i
    · subst i
      simp [fill]
    · simp only [fill, dite_eq_left (Finset.mem_erase.mpr ⟨he, j.property⟩)]
  right_inv p := by
    refine Prod.ext (by simp [fill]) ?_
    funext j
    simp only [fill, dite_eq_left j.property]

private theorem fill_split {U : Finset I} {i : I} (hi : i ∈ U) (z : I → A) (v : ↥U → A) :
    fill U z v = fill (U.erase i) (Function.update z i (splitLabel hi v).1)
      (splitLabel hi v).2 := by
  funext j
  by_cases he : j = i
  · subst j
    simp [fill, hi, splitLabel]
  by_cases hj : j ∈ U
  · simp only [fill, dite_eq_left hj, dite_eq_left (Finset.mem_erase.mpr ⟨he, hj⟩)]
    rfl
  · simp [fill, he, hj]

private theorem prod_fill (p : I → A → ℝ) (U : Finset I) (z : I → A) (v : ↥U → A) :
    (∏ j : ↥U, p j.val (v j)) = ∏ j ∈ U, p j (fill U z v j) := by
  rw [← Finset.prod_coe_sort U]
  simp only [fill, dite_eq_left (Subtype.property _)]

variable [Fintype A]

def avg (p : I → A → ℝ) (U : Finset I) (z : I → A) (F : (I → A) → ℝ) : ℝ :=
  ∑ v : ↥U → A, (∏ i : ↥U, p i.val (v i)) * F (fill U z v)

theorem avg_erase (p : I → A → ℝ) {U : Finset I} {i : I} (hi : i ∈ U)
    (z : I → A) (F : (I → A) → ℝ) :
    avg p U z F = ∑ a, p i a * avg p (U.erase i) (Function.update z i a) F := by
  simp only [avg, Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitLabel hi) _ _ fun v => ?_
  have hi' : fill U z v i = (splitLabel hi v).1 := by
    rw [fill, dite_eq_left hi]
    rfl
  rw [prod_fill p U z v, ← Finset.mul_prod_erase U _ hi, hi', fill_split hi z v,
    prod_fill p (U.erase i) (Function.update z i (splitLabel hi v).1), mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
