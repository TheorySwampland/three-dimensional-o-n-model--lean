module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The finite record sums for relative entropy and total variation
in ising-ii/random.md, line 114. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {I : Type} [Fintype I]

theorem chain_le (p q a b H d : I → ℝ) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, p i = 1) (ht : ∑ i, q i * b i ≤ 1) (hj : ∀ i, Real.exp (H i) ≤ a i)
    (hc : ∀ i, a i ≤ Real.exp (d i) * b i) :
    (∑ i, p i * H i) ≤ (∑ i, p i * (Real.log (p i) - Real.log (q i))) + ∑ i, p i * d i := by
  have h (i : I) : p i * H i ≤
      p i * (Real.log (p i) - Real.log (q i)) + p i * d i + q i * b i - p i := by
    have he : Real.exp (H i - d i) ≤ b i := by
      rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]
      exact (hj i).trans (hc i)
    have hl := Real.add_one_le_exp (H i - d i + Real.log (q i) - Real.log (p i))
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (hq i), Real.exp_log (hp i),
      le_div_iff₀ (hp i)] at hl
    linarith only [hl, mul_le_mul_of_nonneg_left he (hq i).le]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hs] at hsum
  linarith only [hsum, ht]

theorem variation_le (p q a b d : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hb : ∀ i, b i ∈ Set.Icc (0 : ℝ) 1) (hc : ∀ i, a i - b i ≤ d i) :
    (∑ i, p i * a i) - (∑ i, q i * b i) ≤ (∑ i, max (p i - q i) 0) + ∑ i, p i * d i := by
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : (p i - q i) * b i ≤ max (p i - q i) 0 :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hb i).1).trans
      (mul_le_of_le_one_right (le_max_right _ _) (hb i).2)
  linarith only [he, mul_le_mul_of_nonneg_left (hc i) (hp i)]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
