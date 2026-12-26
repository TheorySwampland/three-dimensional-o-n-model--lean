module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Extrapolation to zero from an interval `[z, 2z]` by equally spaced nodes. The loss is
exponential in the degree, uniformly in the scale of the interval, nullcone/diagram.md (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Polynomial

theorem prod_distance {m n : ℕ} (hm : m ≤ n) :
    (∏ j ∈ (range (n + 1)).erase m, |(m : ℝ) - j|) =
      (m.factorial : ℝ) * (n - m).factorial := by
  induction n, hm using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert (notMem_range_self), Nat.sub_self, Nat.factorial_zero,
      Nat.cast_one, mul_one]
    have h1 : ∏ j ∈ range m, |(m : ℝ) - j| = ∏ j ∈ range m, ((m : ℝ) - j) :=
      prod_congr rfl fun j hj => abs_of_nonneg
        (sub_nonneg.mpr (Nat.cast_le.mpr (mem_range.mp hj).le))
    rw [h1, prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  | succ n hmn ih =>
    have h1 : m ≠ n + 1 := by omega
    rw [range_add_one, erase_insert_of_ne h1.symm, prod_insert
      (fun h => notMem_range_self (mem_of_mem_erase h)), ih, Nat.succ_sub hmn,
      Nat.factorial_succ, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))]
    push_cast [Nat.cast_sub hmn]
    ring

/-- The `n + 1` nodes are successive multiples of `r` starting at `n * r`. -/
def node (n : ℕ) (r : ℝ) (j : ℕ) := (n + (j : ℝ)) * r

theorem node_injective (n : ℕ) {r : ℝ} (hr : 0 < r) : Function.Injective (node n r) := by
  intro i j h
  exact Nat.cast_injective (R := ℝ) (add_left_cancel (mul_right_cancel₀ hr.ne' h))

theorem node_mem {n j : ℕ} {r : ℝ} (hr : 0 < r) (hj : j ∈ range (n + 1)) :
    n * r ≤ node n r j ∧ node n r j ≤ 2 * (n * r) := by
  have h : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
  unfold node
  constructor
  · gcongr
    simp
  · nlinarith

theorem node_product {n m : ℕ} {r : ℝ} (hr : 0 < r) (hm : m ≤ n) :
    |∏ j ∈ (range (n + 1)).erase m, (node n r m - node n r j)| =
      (m.factorial : ℝ) * (n - m).factorial * r ^ n := by
  have he (j : ℕ) : |node n r m - node n r j| = |(m : ℝ) - j| * r := by
    rw [node, node, ← sub_mul, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hr]
  rw [abs_prod]
  simp only [he, prod_mul_distrib, prod_const, prod_distance hm, card_erase_of_mem
    (mem_range.mpr (Nat.lt_succ_of_le hm)), card_range, Nat.succ_sub_one]

theorem node_top {n m : ℕ} {r : ℝ} (hr : 0 < r) (hm : m ≤ n) :
    |∏ j ∈ (range (n + 1)).erase m, (0 - node n r j)| ≤
      (2 * (n : ℝ)) ^ n * r ^ n := by
  rw [abs_prod, ← mul_pow]
  have hs : ((range (n + 1)).erase m).card = n := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hm)), card_range, Nat.succ_sub_one]
  refine le_trans (b := ∏ _j ∈ (range (n + 1)).erase m, 2 * (n : ℝ) * r)
    (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_) (by rw [prod_const, hs])
  obtain ⟨h1, h2⟩ := node_mem hr (mem_of_mem_erase hj)
  rw [zero_sub, abs_neg, abs_of_nonneg ((by positivity : 0 ≤ (n : ℝ) * r).trans h1), mul_assoc]
  exact h2

theorem eval_sum {n : ℕ} {r : ℝ} (hr : 0 < r) {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p.eval 0 = ∑ m ∈ range (n + 1),
      (p.eval (node n r m) / ∏ j ∈ (range (n + 1)).erase m, (node n r m - node n r j)) *
        ∏ j ∈ (range (n + 1)).erase m, (0 - node n r j) := by
  have hdeg : p.degree < ((range (n + 1)).card : WithBot ℕ) := by
    rw [card_range]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hp)
  have he := Lagrange.eq_interpolate ((node_injective n hr).injOn
    (s := (↑(range (n + 1)) : Set ℕ))) hdeg
  rw [Lagrange.interpolate_eq_sum] at he
  exact (congrArg (eval 0) he).trans (by
    simp only [eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X])

theorem factorial_cost (n : ℕ) :
    (n : ℝ) ^ n / n.factorial ≤ Real.exp 1 ^ n := by
  have h := Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n
  exact h.trans_eq (by rw [← Real.exp_natCast_mul, mul_one])

/-- Controlling the values on `n+1` points controls the value at zero. -/
theorem interpolate_zero {n : ℕ} {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B) {p : ℝ[X]}
    (hp : p.natDegree ≤ n) (hv : ∀ m ∈ range (n + 1), |p.eval (node n r m)| ≤ B) :
    |p.eval 0| ≤ B * (4 * Real.exp 1) ^ n := by
  rw [eval_sum hr hp]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let A := B * (2 : ℝ) ^ n * ((n : ℝ) ^ n / n.factorial)
  refine le_trans (b := ∑ m ∈ range (n + 1), A * n.choose m) (sum_le_sum fun m hm => ?_) ?_
  · have hm' := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [abs_mul, abs_div, node_product hr hm']
    refine (mul_le_mul (div_le_div_of_nonneg_right (hv _ hm) (by positivity))
      (node_top hr hm') (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold A
    rw [Nat.cast_choose ℝ hm', mul_pow]
    field_simp
  · rw [← mul_sum, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    unfold A
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (factorial_cost n)
      (by positivity)) (by positivity)).trans_eq ?_
    rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
