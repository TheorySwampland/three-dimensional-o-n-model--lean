module

public import ONModel3D.StatisticalMechanics.LeeYang.Wave
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Differentiate the finite exponential of the wave step at an arbitrary
time and at a shifted origin, continuity/cone-heat.md, lines 51–56 and 76–84. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MvPolynomial

private theorem hasDerivAt_series {d : ℕ} (c : ℕ → ℝ) (hc : c (d+1) = 0) (τ : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ n ∈ Finset.range (d+1), u ^ n / n.factorial * c n)
      (∑ n ∈ Finset.range (d+1), τ ^ n / n.factorial * c (n+1)) τ := by
  rw [Finset.sum_range_succ, hc, mul_zero, add_zero]
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun n _ => ?_)
  have h := ((hasDerivAt_pow (n+1) τ).div_const ((n+1).factorial : ℝ)).mul_const (c (n+1))
  have hn : ((n+1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simpa only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hn]
    using h

variable {ι E : Type*} [Fintype ι] [Fintype E] {s : ι} {b : ι → ℝ} {v : E → ι → ℝ}
  {η : ℝ} {P : MvPolynomial ι ℝ} {d : ℕ}

theorem hasDerivAt_evolve (hn : (step s b v η)^[d+1] P = 0) (a : ι → ℝ) (τ : ℝ) :
    HasDerivAt (fun u : ℝ => eval a (evolve d s b v η u P))
      (eval a (step s b v η (evolve d s b v η τ P))) τ := by
  have h := hasDerivAt_series (d := d) (fun n => eval a ((step s b v η)^[n] P))
    (by rw [hn, map_zero]) τ
  simpa only [evolve, step_sum, step_C_mul, map_sum, map_mul, eval_C,
    Function.iterate_succ_apply'] using h

theorem hasDerivAt_shift_evolve (hn : (step s b v η)^[d+1] P = 0) (a : ι → ℝ) (τ : ℝ) :
    HasDerivAt (fun u : ℝ => eval a (evolve d s b v η (τ+u) P))
      (eval a (step s b v η (evolve d s b v η τ P))) 0 := by
  apply HasDerivAt.comp_const_add (f := fun u => eval a (evolve d s b v η u P)) τ 0
  rw [add_zero]
  exact hasDerivAt_evolve hn a τ

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
