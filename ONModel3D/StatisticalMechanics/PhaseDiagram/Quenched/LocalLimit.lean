module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MixtureLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.LocalValue
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Variational

/-! The limiting local variational value in continuity/quenched.md, lines 80–95.
Every stationary Gibbs law gives a limit bounded by the optimum, and a
maximizing ergodic law attains it. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} [CompactSpace (Length.Family N β)]
  (P : Perturbation N) {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_local_limit_le (hp : ∀ ν : Length.Family N β, IsPureGibbsState β ν.val)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (x : ℝ) :
    ∃ z : ℝ, z ≤ P.optimum β x ∧
      Tendsto (fun a => P.localValue β x (box a) μ) atTop (𝓝 z) := by
  obtain ⟨B,_,hlin,hmark⟩ := P.exists_bounds x
  exact exists_limit_le_of_ergodic (F := fun a => P.localReading β x (box a)) ht hg
    (fun a => P.continuous_localReading β x (box a))
    (fun a => P.abs_localReading_le β x hlin hmark (box a))
    (fun ν => ⟨P.value x ν, P.le_optimum x ν, P.tendsto_localValue x ν (hp ν)⟩)

theorem exists_pure_optimum (hp : ∀ ν : Length.Family N β, IsPureGibbsState β ν.val)
    (x : ℝ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν ∧
      IsGibbsState β ν ∧
      Tendsto (fun a => P.localValue β x (box a) ν) atTop (𝓝 (P.optimum β x)) := by
  obtain ⟨ν,hν⟩ := P.exists_optimum (β := β) x
  refine ⟨ν.val, ν.property.2.1, ν.property.1, ?_⟩
  rw [← hν]
  exact P.tendsto_localValue x ν (hp ν)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
