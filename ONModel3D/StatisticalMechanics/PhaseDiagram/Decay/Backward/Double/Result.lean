module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Count

/-! The comparison of two scales on still intervals from the independence on average of the
double labels averaged with the smooth source of the inner scale, replica/reserve.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open MeasureTheory
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- `Combine.Inward` for all large heights from `Average` for all large heights. -/
theorem inward_of_average (hN : 3 ≤ N.val) (h : BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) (hA : ∃ C₁, ∀ C, C₁ ≤ C → Average i j ν (1 / 16) (1 / 8) C) :
    ∃ C₀, ∀ C, C₀ ≤ C → Combine.Inward i j ν (1 / 16) (1 / 8) C := by
  obtain ⟨C₁, hA⟩ := hA
  obtain ⟨C₀, hC₀⟩ := inward_of_pairs hN h hij hq (by norm_num : (0 : ℝ) < 1 / 16)
    (by norm_num : (1 : ℝ) / 16 < 1 / 8)
  refine ⟨max C₀ C₁, fun C hC => hC₀ C ((le_max_left _ _).trans hC) ?_⟩
  exact pairs_of_average (by omega) h hij hq (by norm_num) (by norm_num) le_rfl
    (hA C ((le_max_right _ _).trans hC))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
