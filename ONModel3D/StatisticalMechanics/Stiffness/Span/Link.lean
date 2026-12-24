module

public import ONModel3D.StatisticalMechanics.Stiffness.Span.Point
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The representatives of the bonds near a site are joined at the price of its
weight in almost every environment, continuity/span.md (2) and (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span

open MeasureTheory
open Color (amplitude height shade)
open Mark (Axes)

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : ℕ}

/-- continuity/span.md (2). -/
theorem joinsBonds (hβ : 0 < β) (hn : 4 ≤ n) (hpos : IsPositive β E ν) : JoinsBonds β E ν n := by
  refine ⟨(32 * n) ^ 2 * (12 * (n + 1)), ?_⟩
  filter_upwards [hpos] with η hη u i e he f hf
  exact pick_change hβ hn (fun z _ => (hη z).1) (fun z _ => (hη z).2) u he hf

/-- continuity/span.md (3). -/
theorem joinsSites (hβ : 0 < β) (hn : 4 ≤ n) (hpos : IsPositive β E ν) : JoinsSites β E ν n := by
  refine ⟨2 * (12 / β + 2 * price n), ?_⟩
  filter_upwards [hpos] with η hη u i k
  have hp (z) := amplitude_mem_p E η z
  have hq (z) := amplitude_mem_q E η z
  exact point_change hβ hn (fun z _ => (hη z).1) (fun z _ => (hη z).2)
    ((Color.height_le (fun z => (hp z).1) i).trans (hp i).2)
    ((Color.height_le (fun z => (hq z).1) i).trans (hq i).2) u k

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Span
end
