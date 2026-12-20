module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The two cosine bounds for the small and large frequency regions,
ising-ii/random.md, lines 143–148. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

private theorem cos_fourth (x : ℝ) : Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24 := by
  by_cases hx : x = 0
  · simp [hx]
  have hd (n : ℕ) : iteratedDerivWithin n Real.cos (Set.uIcc 0 x) 0 =
      iteratedDeriv n Real.cos 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (Ne.symm hx))
      Real.contDiff_cos.contDiffAt Set.left_mem_uIcc
  have hp : taylorWithinEval Real.cos 3 (Set.uIcc 0 x) 0 x = 1 - x^2 / 2 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, hd 1, hd 2, hd 3, Real.iteratedDeriv_odd_cos 1,
      Real.iteratedDeriv_even_cos 1, iteratedDeriv_one]
    norm_num [Nat.factorial, smul_eq_mul]
    ring
  obtain ⟨u, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 3) (Ne.symm hx) Real.contDiff_cos.contDiffOn
  rw [← hp, ← sub_le_iff_le_add', he, sub_zero]
  have hu := (le_abs_self _).trans (Real.abs_iteratedDeriv_cos_le_one 4 u)
  rw [show ((Nat.factorial (3+1)):ℝ) = 24 by norm_num [Nat.factorial]]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (show 0 ≤ x^4 by positivity) hu)
    (by norm_num)

theorem one_sub_cos_small {x : ℝ} (hx : |x| ≤ 1/2) :
    (47/96:ℝ)*x^2 ≤ 1 - Real.cos x := by
  have hs := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hs
  linarith only [cos_fourth x, mul_le_mul_of_nonneg_right hs (sq_nonneg x)]

theorem one_sub_cos_large {x : ℝ} (hl : 1/2 ≤ |x|) (hu : |x| ≤ Real.pi) :
    (47/384:ℝ) ≤ 1 - Real.cos x := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hu hl
  rw [Real.cos_abs] at hc
  linarith only [hc, one_sub_cos_small (x := 1/2) (by norm_num)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
