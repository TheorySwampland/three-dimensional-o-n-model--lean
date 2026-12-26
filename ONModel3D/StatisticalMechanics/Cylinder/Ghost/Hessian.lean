module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Definition
import Mathlib.Tactic

/-! The visible Hessian consists of the same interaction in every visible
coordinate. The first derivative follows by reversing a coordinate rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial
open Projection (Poly ev visible outside mem_outside visible_X rot_visible rot_swap ev_mul ev_C)
open FixedCenter.Large.Sign (hiddenPoly loadPoly rot_hiddenPoly pderiv_coord bend)

variable {N : ℕ+} {I : Type} [Fintype I] {a k : Fin N} {A : I → I → ℝ}

theorem visible_hidden (hk : k ≠ a) :
    hiddenPoly k A ∈ visible I a a :=
  sum_mem fun i _ => sum_mem fun j _ => mul_mem ((visible I a a).algebraMap_mem _)
    (mul_mem (visible_X hk hk i) (visible_X hk hk j))

variable [DecidableEq I]

theorem pderiv_hidden (hs : ∀ i j, A i j = A j i) (hk : k ≠ a) (j : I) :
    pderiv (j, k) (hiddenPoly k A) = loadPoly k (A j) := by
  have he := rot_swap hk j (hiddenPoly k A)
  rw [rot_visible hk.symm j (visible_hidden hk j).1,
      rot_hiddenPoly hs j hk.symm, neg_neg] at he
  exact mul_left_cancel₀ (X_ne_zero _) he

theorem pderiv_layers (hs : ∀ i j, A i j = A j i) (hk : k ∈ outside a a) (j : I) :
    pderiv (j, k) (∑ l ∈ outside a a, hiddenPoly l A) = loadPoly k (A j) := by
  rw [map_sum, Finset.sum_eq_single_of_mem k hk, pderiv_hidden hs (mem_outside.mp hk).1]
  intro l _ hl
  exact (visible_hidden hl j).1

theorem bend_layers (hs : ∀ i j, A i j = A j i) (hk : k ∈ outside a a)
    (u : I → Fin N → Poly I N) (i j : I) :
    bend a (∑ l ∈ outside a a, hiddenPoly l A) u i j k = u i k * (u j k * C (A j i)) := by
  have he (l : Fin N) (hl : l ∈ outside a a) :
      pderiv (i, k) (pderiv (j, l) (∑ m ∈ outside a a, hiddenPoly m A)) =
        if l = k then C (A j i) else 0 := by
    rw [pderiv_layers hs hl, loadPoly, map_sum, Finset.sum_eq_single i]
    · rw [pderiv_C_mul, pderiv_coord]; simp [mul_ite]
    · intro n _ hn
      rw [pderiv_C_mul, pderiv_coord]; simp [hn]
    · simp
  rw [bend, Finset.sum_eq_single_of_mem k hk, he k hk, ite_eq_left rfl]
  intro l hl hlk
  rw [he l hl, ite_eq_right hlk, mul_zero]

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

theorem visible_potential (N : ℕ+) (β : ℝ) (p : Site →+ T) :
    potential N β p ∈ visible T 0 0 :=
  sum_mem fun _ hk => visible_hidden (mem_outside.mp hk).1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
