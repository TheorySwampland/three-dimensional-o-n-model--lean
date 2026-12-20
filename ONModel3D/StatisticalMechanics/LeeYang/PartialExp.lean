module

public import ONModel3D.StatisticalMechanics.LeeYang.Damping
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.Tannery

/-! Damped complex exponential series and their derivatives, for the
single-site approximation in continuity/cone-source.md, lines 48–67 and 105–113. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter
open scoped Topology

def partialExp (m k : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range (2*m+2), (multiplier m (n+k) : ℂ) * z^n / n.factorial

private theorem deriv_series {d : ℕ} (c : ℕ → ℂ) (hc : c (d+1) = 0) (z : ℂ) :
    HasDerivAt (fun x : ℂ => ∑ n ∈ Finset.range (d+1), c n * x ^ n / n.factorial)
      (∑ n ∈ Finset.range (d+1), c (n+1) * z ^ n / n.factorial) z := by
  rw [Finset.sum_range_succ, hc, zero_mul, zero_div, add_zero]
  simp only [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun n _ => ?_)
  have h := ((hasDerivAt_pow (n+1) z).const_mul (c (n+1))).div_const ((n+1).factorial : ℂ)
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  simpa only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_left_comm (c (n+1)),
    mul_div_mul_left _ _ hn] using h

theorem hasDerivAt_partialExp (m k : ℕ) (z : ℂ) :
    HasDerivAt (partialExp m k) (partialExp m (k+1) z) z := by
  have h := deriv_series (d := 2*m+1) (fun n => (multiplier m (n+k) : ℂ))
    (by rw [multiplier_zero_of_lt (by omega), Complex.ofReal_zero]) z
  simp only [add_right_comm _ 1 k, Nat.add_assoc _ k 1] at h
  exact h

theorem continuous_partialExp (m k : ℕ) : Continuous (partialExp m k) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_partialExp m k z).continuousAt

theorem partialExp_zero_of_lt {m k : ℕ} (h : 2*m+1 < k) (z : ℂ) :
    partialExp m k z = 0 := by
  apply Finset.sum_eq_zero
  intro n _
  rw [multiplier_zero_of_lt (by omega), Complex.ofReal_zero, zero_mul, zero_div]

private theorem norm_term_le (m k n : ℕ) (z : ℂ) :
    ‖(multiplier m (n+k) : ℂ) * z^n / n.factorial‖ ≤ ‖z‖^n / (n.factorial : ℝ) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg (multiplier_nonneg _ _)]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (multiplier_le_one _ _))
    (Nat.cast_nonneg _)

theorem norm_partialExp_le (m k : ℕ) (z : ℂ) : ‖partialExp m k z‖ ≤ Real.exp ‖z‖ := by
  have h := NormedSpace.expSeries_div_hasSum_exp ‖z‖
  rw [Real.exp_eq_exp_ℝ]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => norm_term_le m k n z).trans ?_)
  exact (h.summable.sum_le_tsum _ (fun n _ =>
    div_nonneg (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg _))).trans_eq h.tsum_eq

theorem tendsto_partialExp (k : ℕ) (z : ℂ) :
    Tendsto (fun m => partialExp m k z) atTop (𝓝 (Complex.exp z)) := by
  rw [Complex.exp_eq_exp_ℂ, ← (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq]
  let f (m n : ℕ) := (multiplier m (n+k) : ℂ) * z^n / n.factorial
  have h : Tendsto (fun m => ∑' n, f m n) atTop (𝓝 (∑' n : ℕ, z^n / n.factorial)) := by
    refine tendsto_tsum_of_dominated_convergence (f := f) (g := fun n => z^n / n.factorial)
      (NormedSpace.expSeries_div_hasSum_exp ‖z‖).summable ?_
      (Eventually.of_forall fun m n => norm_term_le m k n z)
    intro n
    simpa only [Complex.ofReal_one, one_mul] using
      ((tendsto_ofReal_iff.mpr (tendsto_multiplier (n+k))).mul_const (z^n)).div_const
        (n.factorial : ℂ)
  refine h.congr' (Eventually.of_forall fun m => tsum_eq_sum fun n hn => ?_)
  have hn' := mt Finset.mem_range.mpr hn
  rw [multiplier_zero_of_lt (by omega), Complex.ofReal_zero, zero_mul, zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
end
