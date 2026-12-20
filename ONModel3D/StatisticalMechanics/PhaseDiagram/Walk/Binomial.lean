module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Circle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Weight
import Mathlib.Data.Nat.Choose.Sum

/-! Relate the lazy heat kernel to the ordinary walk moments by a finite
binomial expansion, ising-ii/random.md, lines 116–132. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory

theorem lazyMoment_eq (j : ℕ) :
    lazyMoment j = (∑ m ∈ Finset.range (j+1), (j.choose m : ℝ) * moment m) / 2^j := by
  have he (p : Cube) : (1 + symbol p)^j =
      ∑ m ∈ Finset.range (j+1), (j.choose m : ℝ) * symbol p ^ m := by
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one, mul_comm]
  have hi (m : ℕ) (_ : m ∈ Finset.range (j+1)) :
      Integrable (fun p => (j.choose m : ℝ) * symbol p ^ m) grid :=
    (continuous_const.mul (continuous_symbol.pow m)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [lazyMoment, div_pow, he, integral_div, integral_finsetSum _ hi,
    integral_const_mul, moment]

theorem lazyMoment_sum (h : ∀ m, 0 ≤ moment m) (n : ℕ) :
    (∑ j ∈ Finset.range n, lazyMoment j) ≤ 2 * ∑ m ∈ Finset.range n, moment m := by
  simp only [lazyMoment_eq]
  exact lazy_sum moment h n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
