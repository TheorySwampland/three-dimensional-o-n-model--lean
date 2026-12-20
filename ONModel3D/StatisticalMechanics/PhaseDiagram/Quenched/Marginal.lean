module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MeanSet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.PointInterval

/-! Compactness of one-site marginals, continuity/marginal.md, lines 45–59.
The compact mean-state set and the ergodic family have exactly the same
image under evaluation at the origin. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {β : ℝ}

theorem pointLaw_range_eq (N : ℕ+) (hβ : 0 < β) :
    Set.range (Length.pointLaw (N := N) (β := β)) =
      Set.range (fun ν : MeanState N β => ν.val.map (fun σ => σ 0)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨ν,rfl⟩
    exact ⟨⟨ν.val,mem_meanSet ν.property⟩,rfl⟩
  · rintro _ ⟨ν,rfl⟩
    obtain ⟨ρ,hρ⟩ := exists_representative hβ ν
    refine ⟨ρ, ProbabilityMeasure.toMeasure_injective ?_⟩
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [Length.integral_pointLaw ρ F F.continuous, ProbabilityMeasure.toMeasure_map,
      integral_map (measurable_pi_apply 0).aemeasurable F.continuous.aestronglyMeasurable]
    exact (hρ F.toContinuousMap).symm

theorem isCompact_pointLaw (N : ℕ+) (hβ : 0 < β) :
    IsCompact (Set.range (Length.pointLaw (N := N) (β := β))) := by
  let : CompactSpace (MeanState N β) := compact_meanState N hβ
  rw [pointLaw_range_eq N hβ]
  exact isCompact_range ((ProbabilityMeasure.continuous_map (continuous_apply (0 : Site))).comp
    continuous_subtypeVal)

theorem compactMarginals (N : ℕ+) (hβ : 0 < β) : Length.CompactMarginals N β :=
  ⟨isCompact_pointLaw N hβ⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
