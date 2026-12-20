module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! Combine the two oscillation estimates after removing a site,
ising-ii/random.md, lines 93–106. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

theorem oscillation_step {α g h : ℝ} (hα1 : α ≤ 1) (hh : 0 ≤ h) :
    g + 2 * α * h ≤ 3 * max g (Real.sqrt α * h) := by
  have hl := mul_le_mul_of_nonneg_right (Real.le_sqrt_self_iff.mpr hα1) hh
  linarith only [hl, le_max_left g (Real.sqrt α * h), le_max_right g (Real.sqrt α * h)]

theorem oscillation_sum {ι : Type*} (s : Finset ι) {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (a g h : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i)
    {x y : ℝ} (hx : x ≤ ∑ j ∈ s, (a j * g j + 2 * α * h j))
    (hy : y ≤ ∑ j ∈ s, (g j + 2 * α * h j)) :
    max x (Real.sqrt α * y) ≤ ∑ j ∈ s, (a j + 3 * Real.sqrt α) *
      max (g j) (Real.sqrt α * h j) := by
  let M (j : ι) := max (g j) (Real.sqrt α * h j)
  have hm (j : ι) : 0 ≤ M j := (hg j).trans (le_max_left _ _)
  have hs := Real.sqrt_nonneg α
  refine max_le (hx.trans (Finset.sum_le_sum fun j _ => ?_))
    ((mul_le_mul_of_nonneg_left hy hs).trans ?_)
  · rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (ha j)) ?_
    have hl := mul_le_mul_of_nonneg_left (le_max_right (g j) (Real.sqrt α * h j)) hs
    rw [← mul_assoc, Real.mul_self_sqrt hα] at hl
    change 2 * α * h j ≤ 3 * Real.sqrt α * M j
    change α * h j ≤ Real.sqrt α * M j at hl
    linarith only [hl, mul_nonneg hs (hm j)]
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hl := mul_le_mul_of_nonneg_left (oscillation_step (g := g j) hα1 (hh j)) hs
    change Real.sqrt α * (g j + 2 * α * h j) ≤ (a j + 3 * Real.sqrt α) * M j
    change _ ≤ Real.sqrt α * (3 * M j) at hl
    linarith only [hl, mul_nonneg (ha j) (hm j)]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
