module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Factorial
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Factorial.BigOperators

/-! The value at zero of a polynomial from its values on the interval `[1, 2]`,
non-gaussianity/positive/polynomial.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment

open Finset

open Polynomial

theorem prod_abs_sub {i M : ℕ} (h : i ≤ M) :
    ∏ j ∈ (range (M + 1)).erase i, |(i:ℝ) - j| = i.factorial * (M - i).factorial := by
  induction M, h using Nat.le_induction with
  | base =>
    have e : (range (i + 1)).erase i = range i := by
      rw [range_add_one, erase_insert notMem_range_self]
    rw [e, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, ← Nat.descFactorial_self,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [Nat.cast_sub hj.le, abs_of_pos (sub_pos.2 (by exact_mod_cast hj))]
  | succ M h ih =>
    have e : (range (M + 1 + 1)).erase i = insert (M + 1) ((range (M + 1)).erase i) := by
      rw [range_add_one (n := M + 1), erase_insert_of_ne (by omega)]
    rw [e, prod_insert (by simp), ih, show M + 1 - i = M - i + 1 by omega, Nat.factorial_succ,
      abs_sub_comm, abs_of_pos (sub_pos.2 (by exact_mod_cast Nat.lt_succ_of_le h))]
    push_cast [Nat.cast_sub h]
    ring

/-- The weights of the extrapolation from `1 + l / M` to zero. -/
theorem exists_extrapolation {M : ℕ} (hM : 1 ≤ M) : ∃ w : ℕ → ℝ,
    (∀ a : ℕ → ℝ, ∑ l ∈ range (M + 1), w l * ∑ b ∈ range (M + 1), a b * (1 + (l:ℝ) / M) ^ b = a 0) ∧
      ∑ l ∈ range (M + 1), |w l| ≤ 12 ^ M := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  let v : ℕ → ℝ := fun l => 1 + (l:ℝ) / M
  let s := range (M + 1)
  have inj : Set.InjOn v s := fun a _ b _ h => by
    have : (a:ℝ) / M = b / M := add_left_cancel h
    exact_mod_cast (div_left_inj₀ M0.ne').1 this
  refine ⟨fun l => (Lagrange.basis s v l).eval 0, fun a => ?_, ?_⟩
  · let p : ℝ[X] := ∑ b ∈ range (M + 1), C (a b) * X ^ b
    have ev (x : ℝ) : p.eval x = ∑ b ∈ range (M + 1), a b * x ^ b := by
      simp [p, eval_finsetSum]
    have deg : p.degree < #s := by
      rw [card_range]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun b hb => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast mem_range.1 hb)
    have h := congrArg (eval 0) (Lagrange.eq_interpolate inj deg)
    rw [ev, Lagrange.interpolate_apply, eval_finsetSum, sum_eq_single 0 (by simp +contextual)
      (by simp)] at h
    simp only [pow_zero, mul_one, eval_mul, eval_C, ev] at h
    rw [h]
    exact sum_congr rfl fun l _ => mul_comm _ _
  · have bound (i) (hi : i ∈ range (M + 1)) : |(Lagrange.basis s v i).eval 0| ≤
        (2 * M : ℝ) ^ M / M.factorial * (M.choose i : ℝ) := by
      have hi' : i ≤ M := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have e : |(Lagrange.basis s v i).eval 0| = ∏ j ∈ s.erase i, v j * M / |(i:ℝ) - j| := by
        rw [Lagrange.basis, eval_prod, abs_prod]
        refine prod_congr rfl fun j _ => ?_
        have vj : 0 ≤ v j := by positivity
        have : v i - v j = ((i:ℝ) - j) / M := by simp only [v]; ring
        rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, this, zero_sub,
          abs_mul, abs_neg, abs_of_nonneg vj, inv_div, abs_div, abs_of_pos M0]
        ring
      have num : ∏ j ∈ s.erase i, v j * M ≤ (2 * M : ℝ) ^ M := by
        have c : #(s.erase i) = M := by rw [card_erase_of_mem hi, card_range]; rfl
        refine (prod_le_prod₀ (g := fun _ => (2 * M : ℝ)) (fun j _ => by positivity)
          fun j hj => ?_).trans (by rw [prod_const, c])
        have : (j:ℝ) ≤ M := by
          exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 (mem_of_mem_erase hj))
        have : (j:ℝ) / M ≤ 1 := (div_le_one M0).2 this
        simp only [v]; nlinarith
      have f0 : (0:ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
      have ch : (M.choose i : ℝ) = M.factorial / (i.factorial * (M - i).factorial) := by
        rw [eq_div_iff (by positivity), ← mul_assoc]
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
      rw [e, prod_div_distrib, prod_abs_sub hi', ch]
      calc _ ≤ (2 * M : ℝ) ^ M / (i.factorial * (M - i).factorial) := by gcongr
        _ = _ := by field_simp
    refine (sum_le_sum bound).trans ?_
    have total : ∑ i ∈ range (M + 1), (M.choose i : ℝ) = 2 ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    have f0 : (0:ℝ) < M.factorial := by exact_mod_cast M.factorial_pos
    rw [← mul_sum, total, div_mul_eq_mul_div, div_le_iff₀ f0, mul_pow]
    calc 2 ^ M * (M:ℝ) ^ M * 2 ^ M ≤ 2 ^ M * (3 ^ M * M.factorial) * 2 ^ M := by
          gcongr; exact pow_le_factorial M
      _ = 12 ^ M * M.factorial := by
          rw [show (12:ℝ) = 2 * 3 * 2 by norm_num, mul_pow, mul_pow]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment
end
