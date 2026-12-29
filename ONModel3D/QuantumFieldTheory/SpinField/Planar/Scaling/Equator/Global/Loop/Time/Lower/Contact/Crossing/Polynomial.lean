module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound a polynomial on a disk using its values on equally spaced nodes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Finset Polynomial
open scoped Nat

private theorem node_products {i n : ℕ} (hi : i ≤ n) :
    (∏ j ∈ (range (n + 1)).erase i, ‖(i : ℂ) - (j : ℂ)‖) =
      (i.factorial : ℝ) * (n - i).factorial := by
  have hsplit : (range (n + 1)).erase i = range i ∪ Ico (i + 1) (n + 1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hd : Disjoint (range i) (Ico (i + 1) (n + 1)) := by
    apply Finset.disjoint_left.mpr
    intro j hj₁ hj₂
    have h₁ := mem_range.mp hj₁
    have h₂ := (mem_Ico.mp hj₂).1
    omega
  rw [hsplit, prod_union hd]
  congr 1
  · calc
      (∏ j ∈ range i, ‖(i : ℂ) - (j : ℂ)‖) = (↑(∏ j ∈ range i, (i - j)) : ℝ) := by
        rw [Nat.cast_prod]
        apply prod_congr rfl
        intro j hj
        rw [← Nat.cast_sub (mem_range.mp hj).le, Complex.norm_natCast]
      _ = (i.factorial : ℝ) := by
        congr 1
        calc
          (∏ j ∈ range i, (i - j)) = ∏ j ∈ range i, ((i - 1 - j) + 1) := by
            apply prod_congr rfl
            intro j hj
            have := mem_range.mp hj
            omega
          _ = i.factorial := by
            rw [prod_range_reflect (fun j => j + 1), prod_range_add_one_eq_factorial]
  · calc
      (∏ j ∈ Ico (i + 1) (n + 1), ‖(i : ℂ) - (j : ℂ)‖) =
          (↑(∏ j ∈ Ico (i + 1) (n + 1), (j - i)) : ℝ) := by
        rw [Nat.cast_prod]
        apply prod_congr rfl
        intro j hj
        have hij : i ≤ j := by
          have := (mem_Ico.mp hj).1
          omega
        rw [norm_sub_rev, ← Nat.cast_sub hij, Complex.norm_natCast]
      _ = ((n - i).factorial : ℝ) := by
        congr 1
        simpa only [id_eq, show 1 + i = i + 1 by omega,
          show n - i + 1 + i = n + 1 by omega, prod_Ico_id_eq_factorial] using
          (prod_Ico_add_right_sub_eq (f := id) 1 (n - i + 1) i)

private theorem basis_disk_bound {n i : ℕ} (hi : i ≤ n) {c z : ℂ}
    (hc : c ≠ 0) (hz : ‖z‖ ≤ ‖c‖ * n) :
    ‖(Lagrange.basis (range (n + 1)) (fun j : ℕ => c * (j : ℂ)) i).eval z‖ ≤
      Real.exp (4 * n) := by
  have hc₀ : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hcard : ((range (n + 1)).erase i).card = n := by
    rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi)), card_range]
    simp
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X,
    ← div_eq_inv_mul, norm_prod, Complex.norm_div]
  calc
    (∏ j ∈ (range (n + 1)).erase i, ‖z - c * (j : ℂ)‖ / ‖c * (i : ℂ) - c * (j : ℂ)‖) ≤
        ∏ j ∈ (range (n + 1)).erase i, (2 * (n : ℝ)) / ‖(i : ℂ) - (j : ℂ)‖ := by
      apply prod_le_prod₀ (fun _ _ => by positivity)
      intro j hj
      have hjle : j ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_of_mem_erase hj))
      have hbound : ‖z - c * (j : ℂ)‖ ≤ ‖c‖ * (2 * (n : ℝ)) := by
        calc
          ‖z - c * (j : ℂ)‖ ≤ ‖z‖ + ‖c * (j : ℂ)‖ := norm_sub_le _ _
          _ ≤ ‖c‖ * n + ‖c‖ * n := by
            rw [Complex.norm_mul, Complex.norm_natCast]
            exact add_le_add hz (mul_le_mul_of_nonneg_left (by exact_mod_cast hjle) hc₀.le)
          _ = _ := by ring
      rw [← mul_sub, Complex.norm_mul]
      calc
        _ ≤ (‖c‖ * (2 * (n : ℝ))) / (‖c‖ * ‖(i : ℂ) - (j : ℂ)‖) :=
          div_le_div_of_nonneg_right hbound (by positivity)
        _ = _ := mul_div_mul_left _ _ hc₀.ne'
    _ = (2 * (n : ℝ)) ^ n / ((i.factorial : ℝ) * (n - i).factorial) := by
      rw [prod_div_distrib, prod_const, hcard, node_products hi]
    _ = (2 : ℝ) ^ n * ((n : ℝ) ^ n / n.factorial) * (n.choose i : ℝ) := by
      have hn₀ : (n.factorial : ℝ) ≠ 0 := by positivity
      have hi₀ : (i.factorial : ℝ) ≠ 0 := by positivity
      have hni₀ : ((n - i).factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_choose ℝ hi, mul_pow]
      field_simp
    _ ≤ (4 : ℝ) ^ n * Real.exp n := by
      have hchoose : (n.choose i : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.choose_le_two_pow n i
      have hexp := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
      calc
        _ ≤ (2 : ℝ) ^ n * Real.exp n * (2 : ℝ) ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) hchoose
            (by positivity) (by positivity)
        _ = _ := by rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    _ ≤ Real.exp (4 * n) := by
      have hfour : (4 : ℝ) ≤ Real.exp 3 := by
        simpa only [show (3 : ℝ) + 1 = 4 by norm_num] using Real.add_one_le_exp 3
      have hpow : (4 : ℝ) ^ n ≤ Real.exp (3 * n) := by
        rw [Real.exp_mul_natCast]
        exact pow_le_pow_left₀ (by positivity) hfour n
      calc
        _ ≤ Real.exp (3 * n) * Real.exp n := mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Control on equally spaced samples bounds the entire disk of the same radius. -/
theorem polynomial_disk_bound (P : Polynomial ℂ) {n : ℕ} {c : ℂ} (hc : c ≠ 0)
    (hP : P.natDegree ≤ n) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j : ℕ, j ≤ n → ‖P.eval (c * j)‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ ‖c‖ * n) :
    ‖P.eval z‖ ≤ Real.exp (8 * n) * B := by
  let v : ℕ → ℂ := fun j => c * (j : ℂ)
  have hv : Set.InjOn v (range (n + 1)) := by
    intro i _ j _ hij
    exact Nat.cast_injective (mul_left_cancel₀ hc hij)
  have hdeg : P.degree < ((range (n + 1)).card : WithBot ℕ) := by
    rw [card_range]
    exact P.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP))
  have hform : P.eval z =
      ∑ i ∈ range (n + 1), P.eval (v i) * (Lagrange.basis (range (n + 1)) v i).eval z := by
    have he := congrArg (eval z) (Lagrange.eq_interpolate hv hdeg)
    rw [Lagrange.interpolate_apply] at he
    change evalRingHom z P = evalRingHom z
      (∑ i ∈ range (n + 1), C (P.eval (v i)) * Lagrange.basis (range (n + 1)) v i) at he
    rw [map_sum] at he
    simpa only [coe_evalRingHom, eval_mul, eval_C] using he
  rw [hform]
  calc
    ‖∑ i ∈ range (n + 1), P.eval (v i) * (Lagrange.basis (range (n + 1)) v i).eval z‖ ≤
        ∑ i ∈ range (n + 1), ‖P.eval (v i) * (Lagrange.basis (range (n + 1)) v i).eval z‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _i ∈ range (n + 1), B * Real.exp (4 * n) := by
      apply sum_le_sum
      intro i hi
      have hin := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [Complex.norm_mul]
      exact mul_le_mul (h i hin) (basis_disk_bound hin hc hz) (norm_nonneg _) hB
    _ = ((n : ℝ) + 1) * (B * Real.exp (4 * n)) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ Real.exp (8 * n) * B := by
      calc
        _ ≤ Real.exp n * (B * Real.exp (4 * n)) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp n) (by positivity)
        _ = Real.exp ((n : ℝ) + 4 * n) * B := by rw [Real.exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
          have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith)) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
