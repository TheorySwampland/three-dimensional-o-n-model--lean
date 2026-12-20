module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.UpperLimit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ComponentLimit
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ComponentTail

/-! The conditional-mean comparison for a stationary Gibbs state in
continuity/marginal.md, lines 38–42 and 59. Pass the uniformly bounded
single-site errors through the mean-state decomposition. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem conditionalLimit_of_stationary (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) : ConditionalLimit β μ := by
  intro W hW
  let w : C(Spin N, ℝ) := ⟨W, hW⟩
  have hw (v) : W v ∈ Set.Icc (-‖w‖) ‖w‖ :=
    abs_le.mp ((Real.norm_eq_abs (W v)) ▸ w.norm_coe_le_norm v)
  have hc (a) : Continuous (fun σ => |conditional β (box a) W σ - boxMean a W σ|) :=
    ((continuous_conditional β (box a) hW).sub (continuous_boxMean a hW)).abs
  refine tendsto_zero_of_meanState (B := 2 * ‖w‖) hβ ht hg hc ?_
    (fun ν => tendsto_conditional_box_of_meanState hβ ν hW)
  intro a σ
  rw [abs_abs, two_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_le.mpr (conditional_mem β (box a) hW hw σ))
    (abs_le.mpr (boxMean_mem_Icc a hw σ)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
