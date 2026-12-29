module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance.Entropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Variance.Row
import Mathlib.Tactic.Ring

/-! Bounded forward entropy and the square-root redraw estimate
give a prediction depending only on the retained record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance

open Finset
open scoped Real
variable {X Y : Type} [Fintype X] [Fintype Y] {p q h : X → Y → ℝ} {C L : ℝ}

theorem bound (hp : ∀ x y, 0 ≤ p x y) (hmass : (∑ x, mass p x) = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hqmass : ∀ x, (∑ y, q x y) = 1)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) (hh : ∀ x y, |h x y| ≤ 1)
    (hKL : entropy p q ≤ C) (hL : 1 < L) :
    error p h ≤ L*rootCost p q h + 8*(C+1)/Real.log L := by
  calc
    _ ≤ ∑ x, (L*(∑ y,∑ z, (h x y-h x z)^2 * √(p x y*q x y) * √(p x z*q x z)) +
        8*(∑ y, tailMass p q L x y)) :=
      sum_le_sum fun x _ => row_bound hp hq hac hh (zero_lt_one.trans hL).le x
    _ = L*rootCost p q h + 8*(∑ x, ∑ y, tailMass p q L x y) := by
      simp only [sum_add_distrib, ← mul_sum, rootCost]
    _ ≤ L*rootCost p q h + 8*((C+1)/Real.log L) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (tail_bound hp hmass hq hqmass hac hKL hL) (by norm_num))
    _ = _ := by ring

theorem exists_predictor (hp : ∀ x y, 0 ≤ p x y) (hmass : (∑ x, mass p x) = 1)
    (hq : ∀ x y, 0 ≤ q x y) (hqmass : ∀ x, (∑ y, q x y) = 1)
    (hac : ∀ x y, 0 < p x y → 0 < q x y) (hh : ∀ x y, |h x y| ≤ 1)
    (hKL : entropy p q ≤ C) (hL : 1 < L) :
    ∃ g : X → ℝ, (∀ x, |g x| ≤ 1) ∧
      (∑ x, ∑ y, p x y*(h x y-g x)^2) ≤ L*rootCost p q h + 8*(C+1)/Real.log L :=
  ⟨mean p h,mean_bound hp hh,bound hp hmass hq hqmass hac hh hKL hL⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance
