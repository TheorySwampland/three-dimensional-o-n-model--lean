module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Definition
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Root
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A real-rooted polynomial with constant term one is a product of
unit-constant linear factors. Keep exactly d slopes by using zero slopes
for any unused slots. No sign or size restriction on the slopes is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial

variable {d : ℕ} {p : ℝ[X]}

private theorem pad {k : ℕ} (r : Fin k → ℝ)
    (hn : (∏ i, (1 - C (r i) * X)) ≠ 0)
    (hk : (∏ i, (1 - C (r i) * X)).natDegree ≤ d) :
    ∃ a : Fin d → ℝ, (∏ i, (1 - C (r i) * X)) = ∏ i, (1 + C (a i) * X) := by
  induction k generalizing d with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rw [Fin.prod_univ_succ] at hn hk ⊢
    obtain ⟨hl, ht⟩ := mul_ne_zero_iff.mp hn
    by_cases h : r 0 = 0
    · simp only [h, map_zero, zero_mul, sub_zero, one_mul] at hk ⊢
      exact ih (fun i => r i.succ) ht hk
    have hdeg : (1 - C (r 0) * X).natDegree = 1 := by
      rw [natDegree_sub_eq_right_of_natDegree_lt, natDegree_C_mul h, natDegree_X]
      rw [natDegree_one, natDegree_C_mul h, natDegree_X]
      exact zero_lt_one
    rw [natDegree_mul hl ht, hdeg] at hk
    cases d with
    | zero => omega
    | succ d =>
      obtain ⟨a, ha⟩ := ih (d := d) (fun i => r i.succ) ht (by omega)
      refine ⟨Fin.cons (-(r 0)) a, ?_⟩
      rw [ha, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, map_neg, neg_mul, sub_eq_add_neg]

theorem factors (hp : p.Splits) (hk : p.natDegree ≤ d) (h0 : p.coeff 0 = 1) :
    ∃ a : Fin d → ℝ, p = ∏ i, (1 + C (a i) * X) := by
  have hn : p ≠ 0 := fun he => by simp [he] at h0
  obtain ⟨k, r, hr⟩ := NonGaussian.LeeYang.factorization hp ((coeff_zero_eq_eval_zero p).symm.trans h0)
  rw [hr] at hn hk ⊢
  exact pad r hn hk

/-- The first two nonconstant coefficients determine the first two
power sums of the slopes. -/
theorem factor_coeff (a : Fin d → ℝ) :
    let q := ∏ i, (1 + C (a i) * X)
    q.coeff 0 = 1 ∧ q.coeff 1 = ∑ i, a i ∧
      2 * q.coeff 2 = (∑ i, a i)^2 - ∑ i, (a i)^2 := by
  induction d with
  | zero => simp [Polynomial.coeff_one]
  | succ d ih =>
    obtain ⟨h0, h1, h2⟩ := ih (fun i => a i.succ)
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ, add_mul, one_mul,
      mul_right_comm (C (a 0)) X, coeff_add, coeff_mul_X_zero, coeff_mul_X, coeff_C_mul,
      h0, h1, add_zero, mul_one]
    refine ⟨trivial, add_comm _ _, ?_⟩
    linarith only [h2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
