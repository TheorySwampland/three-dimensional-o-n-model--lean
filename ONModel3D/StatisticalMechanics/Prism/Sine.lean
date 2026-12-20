module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Ring

/-! Real sine truncation in prism/sampling.md, lines 53–70. Taking
the Taylor polynomial through even degree leaves the first omitted
odd power as the Lagrange remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

def sinePartial (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ)^k * x^(2*k+1) / (Nat.factorial (2*k+1) : ℝ)

private theorem sinePartial_taylor (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    taylorWithinEval Real.sin (2*n) (Set.uIcc 0 x) 0 x = sinePartial n x := by
  have hd (j : ℕ) : iteratedDerivWithin j Real.sin (Set.uIcc 0 x) 0 =
      iteratedDeriv j Real.sin 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
      Real.contDiff_sin.contDiffAt Set.left_mem_uIcc
  unfold sinePartial
  induction n with
  | zero => simp
  | succ n ih =>
    have he : iteratedDerivWithin (2*n+1+1) Real.sin (Set.uIcc 0 x) 0 = 0 := by
      rw [hd, show 2*n+1+1 = 2*(n+1) by omega, Real.iteratedDeriv_even_sin]
      simp
    have ho : iteratedDerivWithin (2*n+1) Real.sin (Set.uIcc 0 x) 0 = (-1 : ℝ)^n := by
      rw [hd, Real.iteratedDeriv_odd_sin]
      simp
    rw [show 2 * (n+1) = 2*n+1+1 by omega, taylorWithinEval_succ, taylorWithinEval_succ,
      he, smul_zero, add_zero, ih, Finset.sum_range_succ, ho, smul_eq_mul, sub_zero,
      Nat.factorial_succ]
    push_cast
    ring

theorem abs_sin_sub_sinePartial_le (n : ℕ) (x : ℝ) :
    |Real.sin x - sinePartial n x| ≤ |x|^(2*n+1) / (Nat.factorial (2*n+1) : ℝ) := by
  by_cases hx : x = 0
  · subst x
    simp [sinePartial]
  obtain ⟨t, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 2*n) (Ne.symm hx) Real.contDiff_sin.contDiffOn
  rw [← sinePartial_taylor n hx, he, sub_zero, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial (2*n+1)))]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity)
    (Real.abs_iteratedDeriv_sin_le_one _ t)) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
