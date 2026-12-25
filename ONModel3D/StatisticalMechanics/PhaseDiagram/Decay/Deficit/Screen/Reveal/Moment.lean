module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Tail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The moments of a martingale on the tree of reports, restricted to the records on which
the predictable variance is small. The last step in the first section of
non-gaussianity/positive/coarse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open Finset Report

variable {K : ℕ} {w : Record K → ℝ} {d u : Fin K → Record K → ℝ} {b σ : ℝ} {r : ℕ}

/-- An even power against the two exponentials. -/
theorem pow_le_exp {t : ℝ} (ht : 0 < t) (x : ℝ) (r : ℕ) : x ^ (2 * r) ≤
    (2 * r / t) ^ (2 * r) * (Real.exp (t * x) + Real.exp (-(t * x))) := by
  have h1 := Real.pow_div_factorial_le_exp (|t * x|) (abs_nonneg _) (2 * r)
  rw [div_le_iff₀ (by positivity), (even_two_mul r).pow_abs, mul_pow] at h1
  have h2 : Real.exp |t * x| ≤ Real.exp (t * x) + Real.exp (-(t * x)) := by
    rcases abs_choice (t * x) with h | h <;> rw [h] <;>
      linarith [Real.exp_pos (t * x), Real.exp_pos (-(t * x))]
  have h3 : ((2 * r).factorial : ℝ) ≤ (2 * r) ^ (2 * r) := by
    exact_mod_cast Nat.factorial_le_pow (2 * r)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  refine h1.trans ?_
  rw [mul_comm]
  exact mul_le_mul h3 h2 (Real.exp_pos _).le (by positivity)

open scoped Classical in
/-- The restricted moments. -/
theorem moment_le (h : Bounded w d u b) (hr : 1 ≤ r) (hσ : 0 < σ) (hb : √r * b ≤ σ)
    {E : Record K → Prop} (hE : ∀ ξ, E ξ → ∑ i, u i ξ ≤ σ ^ 2) :
    ∑ ξ with E ξ, w ξ * partialSum d K ξ ^ (2 * r) ≤ (8 * σ * √r) ^ (2 * r) * ∑ ξ, w ξ := by
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have hs := Real.sqrt_pos.mpr hr0
  have hs2 := Real.sq_sqrt hr0.le
  set t := √r / σ with ht
  have ht0 : 0 < t := div_pos hs hσ
  have hb' : t * b ≤ 1 := by rwa [ht, div_mul_eq_mul_div, div_le_one hσ]
  have h1 := h.exponential ht0.le hb'
  have h2 := h.neg.exponential ht0.le hb'
  have h3 (ξ : Record K) : partialSum (fun i ξ => -d i ξ) K ξ = -partialSum d K ξ := by
    simp [partialSum]
  have h4 : ∀ ξ, E ξ → t ^ 2 * ∑ i, u i ξ ≤ r := fun ξ hξ => by
    refine (mul_le_mul_of_nonneg_left (hE ξ hξ) (sq_nonneg t)).trans_eq ?_
    rw [ht, div_pow, hs2]
    field_simp
  have h5 (ξ : Record K) (hξ : ξ ∈ univ.filter E) : w ξ * partialSum d K ξ ^ (2 * r) ≤
      (2 * r / t) ^ (2 * r) * Real.exp r *
        (w ξ * Real.exp (t * partialSum d K ξ - t ^ 2 * ∑ i, u i ξ) +
          w ξ * Real.exp (t * partialSum (fun i ξ => -d i ξ) K ξ - t ^ 2 * ∑ i, u i ξ)) := by
    have h6 := h4 ξ ((mem_filter_univ _).mp hξ)
    have h7 (y : ℝ) : Real.exp y ≤ Real.exp r * Real.exp (y - t ^ 2 * ∑ i, u i ξ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine (mul_le_mul_of_nonneg_left ((pow_le_exp ht0 _ r).trans (mul_le_mul_of_nonneg_left
      (add_le_add (h7 _) (h7 _)) (by positivity))) (h.weight ξ)).trans_eq ?_
    rw [h3, mul_neg]
    ring
  have h6 : 2 * Real.exp r ≤ 4 ^ (2 * r) := by
    have h7 : Real.exp r ≤ 4 ^ r := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) r
    have h8 : (2:ℝ) ≤ 4 ^ r := (by norm_num : (2:ℝ) ≤ 4 ^ 1).trans
      (pow_le_pow_right₀ (by norm_num) hr)
    rw [two_mul r, pow_add]
    exact mul_le_mul h8 h7 (Real.exp_pos _).le (by positivity)
  have h9 : 2 * r / t = 2 * σ * √r := by
    rw [ht]
    field_simp
    exact hs2.symm
  have h10 (ξ : Record K) (x : ℝ) : 0 ≤ w ξ * Real.exp x :=
    mul_nonneg (h.weight ξ) (Real.exp_pos _).le
  calc _ ≤ _ := Finset.sum_le_sum h5
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun ξ _ _ =>
      mul_nonneg (by positivity) (add_nonneg (h10 ξ _) (h10 ξ _))
    _ ≤ (2 * r / t) ^ (2 * r) * Real.exp r * (∑ ξ, w ξ + ∑ ξ, w ξ) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = (2 * σ * √r) ^ (2 * r) * (2 * Real.exp r) * ∑ ξ, w ξ := by
      rw [h9]
      ring
    _ ≤ (2 * σ * √r) ^ (2 * r) * 4 ^ (2 * r) * ∑ ξ, w ξ := by
      have := Finset.sum_nonneg fun ξ (_ : ξ ∈ univ) => h.weight ξ
      gcongr
    _ = _ := by
      rw [← mul_pow]
      ring_nf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
