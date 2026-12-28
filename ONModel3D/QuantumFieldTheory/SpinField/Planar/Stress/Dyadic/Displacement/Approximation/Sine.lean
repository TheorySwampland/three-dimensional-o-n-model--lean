module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Weight
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A uniform sine approximation in the weighted report norm
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation

variable {m : ℕ}

open Filter
open scoped Topology

def term (t : ℝ) (n : ℕ) : ℝ :=
  (-1)^n * t^(2*n+1) / ((2*n+1).factorial : ℝ)

private theorem term_le (t : ℝ) (n : ℕ) : ‖term t n‖ ≤ (1/2:ℝ)^n * Real.exp (2*|t|) := by
  simp only [Real.norm_eq_abs, term, abs_div, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul, Nat.abs_cast]
  exact (Gap.Report.term_bound t (2*n+1)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (by omega)) (Real.exp_nonneg _))

theorem sine_error (t : ℝ) (k : ℕ) :
    |Real.sin t - ∑ n ∈ Finset.range k, term t n| ≤
      2 * (1/2:ℝ)^k * Real.exp (2*|t|) := by
  have hs : HasSum (term t) (Real.sin t) := Real.hasSum_sin _
  have h := hs.summable.sum_add_tsum_nat_add k
  rw [hs.tsum_eq] at h
  let B := (1/2:ℝ)^k * Real.exp (2*|t|)
  have hG := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right B
  have hle (n : ℕ) : ‖term t (n+k)‖ ≤ (1/2:ℝ)^n * B :=
    (term_le t _).trans_eq (by rw [pow_add]; unfold B; ring)
  rw [← h, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    hle hG)).trans ?_
  refine ((Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hG).tsum_le_tsum hle
    hG).trans_eq ?_
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  unfold B
  ring

def partialSine (p : Poly m) (k : ℕ) : Poly m :=
  ∑ n ∈ Finset.range k,
    MvPolynomial.C ((-1:ℝ)^n / ((2*n+1).factorial : ℝ)) * p^(2*n+1)

theorem eval_partial (p : Poly m) (y : Values m) (k : ℕ) :
    MvPolynomial.eval y (partialSine p k) =
      ∑ n ∈ Finset.range k, term (MvPolynomial.eval y p) n := by
  simp only [partialSine, map_sum, map_mul, map_pow, MvPolynomial.eval_C]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold term
  ring

theorem fit_sine (p : Poly m) {D L : ℝ}
    (hp : ∀ y : Values m, |MvPolynomial.eval y p| ≤ D + L * ‖y‖) :
    Fit (fun y : Values m => Real.sin (MvPolynomial.eval y p)) := by
  intro a ha ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (2 * Real.exp (2*D + L^2/a))
  rw [mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually_le_const hε).exists
  refine ⟨partialSine p k, fun y => ?_⟩
  rw [eval_partial]
  have hpow : 2 * |MvPolynomial.eval y p| ≤ (2*D + L^2/a) + a * ‖y‖^2 := by
    refine (mul_le_mul_of_nonneg_left (hp y) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    apply le_of_mul_le_mul_left _ ha
    rw [mul_add a (2*D + _), mul_add a (2*D), mul_div_cancel₀ _ ha.ne']
    nlinarith only [sq_nonneg (a * ‖y‖ - L)]
  refine (sine_error _ k).trans ?_
  have he := Real.exp_le_exp.mpr hpow
  rw [Real.exp_add] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2 * (1/2:ℝ)^k)).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hk (Real.exp_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation
end
