module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ComponentLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.ComponentTail
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.RepresentValue

/-! Local values on stationary Gibbs states, continuity/marginal.md, lines 38–59.
Each mean-state component has the same one-site marginal as an ergodic
representative. The bound on representatives therefore passes to the mixture. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} (P : Perturbation N) {β b : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_limit_le_of_bound (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (x : ℝ) (hbound : ∀ ρ : Length.Family N β, P.value x ρ ≤ b) :
    ∃ z : ℝ, z ≤ b ∧ Tendsto (fun a => P.localValue β x (box a) μ) atTop (𝓝 z) := by
  obtain ⟨_, _, hlin, hmark⟩ := P.exists_bounds x
  refine exists_limit_le_of_meanState (F := fun a => P.localReading β x (box a)) hβ ht hg
    (fun a => P.continuous_localReading β x (box a))
    (fun a => P.abs_localReading_le β x hlin hmark (box a)) fun ν => ?_
  obtain ⟨ρ, hr⟩ := exists_representative hβ ν
  exact ⟨_, hbound ρ, P.tendsto_value_of_representative x ν ρ hr
    (fun _ hW => tendsto_conditional_of_meanState hβ ν hW)⟩

theorem tendsto_localValue_of_ergodic (hβ : 0 < β) (x : ℝ) (ν : Length.Family N β) :
    Tendsto (fun a => P.localValue β x (box a) ν.val) atTop (𝓝 (P.value x ν)) := by
  let ρ : MeanState N β := ⟨ν.val, mem_meanSet ν.property⟩
  exact P.tendsto_value_of_representative x ρ ν (fun _ => rfl)
    (fun _ hW => tendsto_conditional_of_meanState hβ ρ hW)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Perturbation
end
