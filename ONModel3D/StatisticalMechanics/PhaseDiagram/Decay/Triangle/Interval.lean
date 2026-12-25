module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Complete
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Result

/-! The bound of the defect of an interval of scales for every boundary state,
non-gaussianity/summable/triangle.md, (1), in both forms of that page. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Finset MeasureTheory
open Duration (Window two)
open Ratio (IsSource IsCost Transfer Single defect wave)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem pair_seam (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : PairSeam i j ν := fun m hm => by
  obtain ⟨ω, _, hω⟩ := Ratio.Trace.Seam.exists_seam h hij 0 false hm
  exact ⟨ω, hω⟩

/-- The costs of the scales of a boundary state. -/
theorem costs (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : ∃ μ e : ℕ → ℝ,
    IsCost i j ν μ e ∧ Transfer i j ν e ∧ Single i j ν μ ∧ ∀ l, 0 < μ l :=
  exists_cost h hij (pair_seam h hij)

/-- The defect of an interval with the logarithm of its length and of its inverse cost. -/
theorem defect_log (h : Threshold.BoundaryState β ν) (hij : i ≠ j) :
    ∃ μ : ℕ → ℝ, (∀ l, 0 < μ l) ∧ Summable μ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (p : Window) (a b : ℕ), IsSource p (2 ^ a / 1000) → a < b →
        defect i j ν p (wave b - wave a) (wave b - wave a) +
            two i j ν p (wave b - wave a) ^ 2 ≤
          C * (∑ l ∈ Ico a b, μ l) *
            Real.log (2 + (b - a : ℕ) + 1 / ∑ l ∈ Ico a b, μ l) :=
  interval_defect h hij (pair_seam h hij) (Ratio.hilbert_schmidt h hij)

/-- The form used by the combination. -/
theorem interval (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : Combine.Interval i j ν := by
  obtain ⟨μ, e, hc, ht, hs, _⟩ := costs h hij
  exact Combine.interval_of_cost h (two_le hij) hij (Product.positive hij h) hc ht hs
    (Ratio.hilbert_schmidt h hij)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
