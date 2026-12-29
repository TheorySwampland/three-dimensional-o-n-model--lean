module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite conditional predictions and the square-root-weighted
two-copy discrepancy for discarded angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance

open Finset
open scoped Real

variable {X Y : Type} [Fintype Y]

/-- The marginal mass of the angles that are retained. -/
def mass (p : X → Y → ℝ) (x : X) : ℝ := ∑ y, p x y

/-- The true conditional mean. It takes value zero on rows of zero mass. -/
def mean (p h : X → Y → ℝ) (x : X) : ℝ := (∑ y, p x y * h x y) / mass p x

/-- One likelihood ratio against the proposed conditional law. -/
def likelihood (p q : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  p x y / (mass p x * q x y)

/-- The true mass assigned to one entry above a likelihood cutoff. -/
def tailMass (p q : X → Y → ℝ) (L : ℝ) (x : X) (y : Y) : ℝ :=
  if L < likelihood p q x y then p x y else 0

theorem mass_nonneg {p : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y) (x : X) :
    0 ≤ mass p x := sum_nonneg fun y _ => hp x y

theorem le_mass {p : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y) (x : X) (y : Y) :
    p x y ≤ mass p x := single_le_sum (fun z _ => hp x z) (mem_univ y)

theorem mean_bound {p h : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y)
    (hh : ∀ x y, |h x y| ≤ 1) (x : X) : |mean p h x| ≤ 1 := by
  rcases (mass_nonneg hp x).eq_or_lt with hz | hs
  · simp [mean, hz.symm]
  rw [mean, abs_div, abs_of_pos hs, div_le_iff₀ hs, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp x y)]
  exact mul_le_of_le_one_right (hp x y) (hh x y)

variable [Fintype X]

def entropy (p q : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p x y * Real.log (likelihood p q x y)

def rootCost (p q h : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, (h x y-h x z)^2 * √(p x y * q x y) * √(p x z * q x z)

def error (p h : X → Y → ℝ) : ℝ := ∑ x, ∑ y, p x y * (h x y - mean p h x)^2

theorem error_nonneg {p h : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y) : 0 ≤ error p h :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hp x y) (sq_nonneg _)

theorem rootCost_nonneg (p q h : X → Y → ℝ) : 0 ≤ rootCost p q h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Variance
end
