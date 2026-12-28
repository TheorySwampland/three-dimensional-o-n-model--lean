module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Flip
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Weighted tests with finite overlap. An upper bound for the
degree of the overlap graph replaces exact orthogonality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Finset
open scoped Classical

variable {X I : Type} [Fintype X] (w : X → ℝ) (J : Finset I) (T : I → X → ℝ) (g : X → ℝ)

theorem pair_comm (f : X → ℝ) : pair w f g = pair w g f := by
  unfold pair
  exact sum_congr rfl fun x _ => by rw [mul_comm (f x) (g x)]

theorem pair_sum : pair w (∑ i ∈ J, T i) g = ∑ i ∈ J, pair w (T i) g := by
  unfold pair
  simp_rw [Finset.sum_apply,sum_mul,mul_sum]
  rw [sum_comm]

theorem pair_nonneg (hw : ∀ x, 0 < w x) : 0 ≤ pair w g g :=
  sum_nonneg fun x _ => mul_nonneg (hw x).le (mul_self_nonneg _)

theorem two_pair (hw : ∀ x, 0 < w x) (f : X → ℝ) :
    2 * pair w f g ≤ pair w f f + pair w g g := by
  unfold pair
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  linarith only [mul_nonneg (hw x).le (sq_nonneg (f x - g x))]

variable (R : I → I → Prop) {D : ℝ}

def row (i j : I) := if R i j then pair w (T i) (T i) else 0

theorem row_sum (hw : ∀ x, 0 < w x)
    (hD : ∀ i ∈ J, ((J.filter (R i)).card:ℝ) ≤ D) :
    ∑ i ∈ J, ∑ j ∈ J, row w T R i j ≤ D * ∑ i ∈ J, pair w (T i) (T i) := by
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  unfold row
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hD i hi) (pair_nonneg w _ hw)

theorem overlap (hw : ∀ x, 0 < w x) (hs : ∀ i j, R i j → R j i)
    (ho : ∀ i ∈ J, ∀ j ∈ J, ¬ R i j → pair w (T i) (T j) = 0)
    (hD : ∀ i ∈ J, ((J.filter (R i)).card:ℝ) ≤ D) :
    pair w (∑ i ∈ J, T i) (∑ i ∈ J, T i) ≤ D * ∑ i ∈ J, pair w (T i) (T i) := by
  have h (i j : I) (hi : i ∈ J) (hj : j ∈ J) :
      2 * pair w (T j) (T i) ≤ row w T R i j + row w T R j i := by
    by_cases hr : R i j
    · simp only [row,ite_eq_left hr,ite_eq_left (hs _ _ hr)]
      rw [add_comm]
      exact two_pair w _ hw _
    · have hl : ¬ R j i := fun h => hr (hs _ _ h)
      simp [ho j hj i hi hl,row,hr,hl]
  have hb : 2 * pair w (∑ i ∈ J, T i) (∑ i ∈ J, T i) ≤
      ∑ i ∈ J, ∑ j ∈ J, (row w T R i j + row w T R j i) := by
    rw [pair_sum,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [pair_comm,pair_sum,mul_sum]
    exact sum_le_sum fun j hj => h i j hi hj
  simp_rw [sum_add_distrib] at hb
  rw [sum_comm (f := fun i j => row w T R j i)] at hb
  linarith only [hb,row_sum w J T R hw hD]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
