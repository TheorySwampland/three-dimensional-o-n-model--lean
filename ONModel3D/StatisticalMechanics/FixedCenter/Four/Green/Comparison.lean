module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Row

/-! A nonnegative scalar matrix dominates each block in norm. Domination
is stable under multiplication and under the series for the inverse
square root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix

variable {V R : Type*} [NormedRing R]

def Dominates (T : Matrix V V ℝ) (M : Matrix V V R) : Prop :=
  ∀ i j, ‖M i j‖ ≤ T i j

variable {T U : Matrix V V ℝ} {M W : Matrix V V R}

theorem Dominates.nonneg (h : Dominates T M) (i j : V) : 0 ≤ T i j :=
  (norm_nonneg _).trans (h i j)

variable [Fintype V]

theorem Dominates.mul (h : Dominates T M) (g : Dominates U W) :
    Dominates (T*U) (M*W) := by
  intro i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact norm_sum_le_of_le _ fun k _ => (norm_mul_le _ _).trans
    (mul_le_mul (h i k) (g k j) (norm_nonneg _) (h.nonneg _ _))

theorem Dominates.small (h : Dominates T M) (ht : Small T) : Small M := by
  intro i
  refine lt_of_le_of_lt ?_ (ht i)
  exact sum_le_sum fun j _ => (h i j).trans (le_abs_self _)

variable [DecidableEq V]

theorem Dominates.pow (h : Dominates T M) (h₁ : ‖(1:R)‖ ≤ 1) (n : ℕ) :
    Dominates (T^n) (M^n) := by
  induction n with
  | zero =>
    intro i j
    by_cases he : i = j
    · simpa only [pow_zero, he, Matrix.one_apply_eq] using h₁
    simp only [pow_zero, Matrix.one_apply_ne he, norm_zero, le_refl]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

variable [NormedAlgebra ℝ R]

omit [Fintype V] [DecidableEq V] in
theorem Dominates.smul (h : Dominates T M) {r : ℝ} (hr : 0 ≤ r) :
    Dominates (r • T) (r • M) := by
  intro i j
  rw [Matrix.smul_apply, Matrix.smul_apply, norm_smul, Real.norm_of_nonneg hr, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h i j) hr

variable [FiniteDimensional ℝ R]

theorem Dominates.half (h : Dominates T M) (h₁ : ‖(1:R)‖ ≤ 1) (ht : Small T) :
    Dominates (half T) (half M) := by
  intro i j
  refine ((h.small ht).entry i j).norm_le_of_bounded (ht.entry i j) fun n => ?_
  exact ((h.pow h₁ n).smul (coeff_nonneg n)) i j

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
