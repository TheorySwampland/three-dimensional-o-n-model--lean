module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Basic

/-! Change one edge endpoint at a time and add the resulting bounds,
ising-ii/random.md, lines 101 and 110. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {I A : Type} [DecidableEq I]

theorem telescope (S : Finset I) (F : (I → A) → ℝ) (d : I → ℝ) (x y : I → A)
    (h : ∀ i ∈ S, ∀ v : I → A,
      |F (Function.update v i (x i)) - F (Function.update v i (y i))| ≤ d i) :
    |F x - F (fun i => if i ∈ S then y i else x i)| ≤ ∑ i ∈ S, d i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let v (j : I) := if j ∈ S then y j else x j
    have hv : Function.update v i (x i) = v :=
      Function.update_eq_self_iff.mpr (by simp [v, hi])
    have hw : Function.update v i (y i) =
        fun j => if j ∈ insert i S then y j else x j := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, v]
    have he := h i (Finset.mem_insert_self i S) v
    rw [hv, hw] at he
    rw [Finset.sum_insert hi, add_comm]
    exact (abs_sub_le _ (F v) _).trans
      (add_le_add (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) he)

theorem telescope_of_agree (S : Finset I) (F : (I → A) → ℝ) (d : I → ℝ) (x y : I → A)
    (hxy : ∀ i ∉ S, x i = y i)
    (h : ∀ i ∈ S, ∀ v : I → A,
      |F (Function.update v i (x i)) - F (Function.update v i (y i))| ≤ d i) :
    |F x - F y| ≤ ∑ i ∈ S, d i := by
  have he : (fun i => if i ∈ S then y i else x i) = y := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi, hxy]
  simpa only [he] using telescope S F d x y h

end QFTModel.ONModel3D.StatisticalMechanics.Directional
