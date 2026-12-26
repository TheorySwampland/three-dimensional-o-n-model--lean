module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel.Moment
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Differentiating the radial series gives the next order. In logarithmic
strength the coefficient and its marked version then satisfy a closed
two-dimensional system. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel

variable {d : ℝ}

theorem hasDerivAt_seriesTerm (j n : ℕ) (r : ℝ) :
    HasDerivAt (seriesTerm j (n + 1)) (seriesTerm (j + 1) n r) r := by
  refine (((hasDerivAt_pow (n + 1) r).div_const (↑(n + 1).factorial : ℝ)).div_const
    (↑(j + (n + 1)).factorial : ℝ)).congr_deriv ?_
  rw [seriesTerm, Nat.factorial_succ n, Nat.cast_mul, Nat.add_sub_cancel,
    show j + (n + 1) = j + 1 + n by omega]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem series_split (j : ℕ) (r : ℝ) :
    series j r = 1 / j.factorial + ∑' n, seriesTerm j (n + 1) r := by
  have h := (hasSum_series j r).summable.sum_add_tsum_nat_add 1
  simpa [seriesTerm, series] using h.symm

theorem hasDerivAt_series (j : ℕ) (r : ℝ) :
    HasDerivAt (series j) (series (j + 1) r) r := by
  let R := |r| + 1
  have hr : r ∈ Set.Ioo (-R) R := abs_lt.mp (lt_add_one _)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => seriesTerm j (n + 1)) (g' := seriesTerm (j + 1))
    (Real.summable_pow_div_factorial R) isOpen_Ioo isPreconnected_Ioo
    (fun n x _ => hasDerivAt_seriesTerm j n x)
    (fun n x hx => seriesTerm_le (abs_lt.mpr hx).le _ _) hr
    ((summable_nat_add_iff 1).mpr (hasSum_series j r).summable) hr
  rw [funext (series_split j)]
  exact h.const_add _

theorem continuous_I (j : ℕ) : Continuous fun d => I d j := by
  have hc : Continuous (series j) := continuous_iff_continuousAt.mpr
    fun r => (hasDerivAt_series j r).continuousAt
  simp only [I_eq]
  exact ((continuous_id.div_const _).pow _).mul (hc.comp ((continuous_id.div_const _).pow _))

theorem continuous_H (j : ℕ) : Continuous fun d => H d j :=
  (continuous_const.mul (continuous_I j)).add (continuous_id.mul (continuous_I (j + 1)))

theorem hasDerivAt_I (hd : 0 < d) (j : ℕ) :
    HasDerivAt (fun r => I r j) (H d j / d) d := by
  have hx : HasDerivAt (fun r : ℝ => r / 2) (1 / 2) d := (hasDerivAt_id' d).div_const _
  have h2 : HasDerivAt (fun r : ℝ => (r / 2) ^ 2) (d / 2) d := by
    exact (hx.pow 2).congr_deriv (by norm_num; ring)
  have hg := (hasDerivAt_series j ((d / 2) ^ 2)).comp d h2
  simp only [I_eq]
  refine ((hx.pow j).fun_mul hg).congr_deriv ?_
  have hp : (j : ℝ) * (d / 2) ^ (j - 1) * (d / 2) = j * (d / 2) ^ j := by
    cases j with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel, pow_succ, mul_assoc]
  simp only [H, I_eq, Pi.pow_apply, Function.comp_apply, pow_succ (d / 2) j]
  apply (eq_div_iff hd.ne').mpr
  linear_combination series j ((d / 2) ^ 2) * hp

theorem hasDerivAt_H (hd : 0 < d) (j : ℕ) :
    HasDerivAt (fun r => H r j) ((((j : ℝ) ^ 2 + d ^ 2) * I d j) / d) d := by
  refine (((hasDerivAt_I hd j).const_mul (j : ℝ)).fun_add
    ((hasDerivAt_id' d).fun_mul (hasDerivAt_I hd (j + 1)))).congr_deriv ?_
  rw [H_succ, H, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bessel
end
