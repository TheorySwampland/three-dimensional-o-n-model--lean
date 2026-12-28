module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Homogeneity and convexity under conditioning for the variation
and the squared Hellinger distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory

/-- Two separations between finite positive measures, both without a factor one half. -/
inductive Distance where
  | variation
  | square

namespace Distance

def gap : Distance → ℝ → ℝ → ℝ
  | .variation, x, y => |x - y|
  | .square, x, y => (Real.sqrt x - Real.sqrt y) ^ 2

theorem gap_nonneg (i : Distance) (x y : ℝ) : 0 ≤ i.gap x y := by
  cases i
  · exact abs_nonneg _
  exact sq_nonneg _

theorem gap_symm (i : Distance) (x y : ℝ) : i.gap x y = i.gap y x := by
  cases i
  · exact abs_sub_comm _ _
  rw [gap, gap]
  ring

theorem gap_le (i : Distance) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    i.gap x y ≤ x + y := by
  cases i
  · rw [gap, abs_le]
    constructor <;> linarith only [hx, hy]
  rw [gap, sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]
  linarith only [mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem gap_triangle (i : Distance) (x y t : ℝ) :
    i.gap x y ≤ 2 * (i.gap x t + i.gap y t) := by
  cases i
  · rw [gap, gap, gap, abs_sub_comm y]
    exact (abs_sub_le x t y).trans (le_mul_of_one_le_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) one_le_two)
  rw [gap, gap, gap]
  linarith only [sq_nonneg (Real.sqrt x + Real.sqrt y - 2 * Real.sqrt t)]

theorem gap_mul (i : Distance) {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    i.gap (a * x) (a * y) = a * i.gap x y := by
  cases i
  · rw [gap, ← mul_sub, abs_mul, abs_of_nonneg ha, gap]
  rw [gap, Real.sqrt_mul ha, Real.sqrt_mul ha, ← mul_sub, mul_pow, Real.sq_sqrt ha, gap]

theorem continuous_gap {Z : Type} [TopologicalSpace Z] (i : Distance) {f g : Z → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => i.gap (f z) (g z) := by
  cases i
  · exact (hf.sub hg).abs
  exact (hf.sqrt.sub hg.sqrt).pow 2

variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {f : Z → ℝ}

theorem mean (i : Distance) (ρ : Measure Z) [IsProbabilityMeasure ρ]
    (hf : Continuous f) (hp : ∀ z, 0 ≤ f z) :
    i.gap (∫ z, f z ∂ρ) 1 ≤ ∫ z, i.gap (f z) 1 ∂ρ := by
  have hi := hf.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  cases i
  · have h := abs_integral_le_integral_abs (μ := ρ) (f := fun z => f z - 1)
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at h
    exact h
  have hj := hf.sqrt.integrable_of_hasCompactSupport (μ := ρ) (.of_compactSpace _)
  have hu : (∫ z, Real.sqrt (f z) ∂ρ) ^ 2 ≤ ∫ z, f z ∂ρ := by
    have ht := (even_two.convexOn_pow (𝕜 := ℝ)).map_integral_le
      (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ => Set.mem_univ _) hj
      ((hf.sqrt.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    simpa only [Real.sq_sqrt (hp _)] using ht
  have he (x : ℝ) (hx : 0 ≤ x) : Distance.square.gap x 1 = (x - 2 * Real.sqrt x) + 1 := by
    rw [gap, Real.sqrt_one, sub_sq, Real.sq_sqrt hx]
    ring
  rw [he _ (integral_nonneg hp)]
  simp only [he _ (hp _)]
  have h₁ : Integrable (fun z => f z - 2 * Real.sqrt (f z)) ρ := hi.sub (hj.const_mul _)
  rw [integral_add h₁ (integrable_const _), integral_sub hi (hj.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith only [Real.le_sqrt_of_sq_le hu]

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
