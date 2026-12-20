module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Family
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Correlation
import ONModel3D.StatisticalMechanics.PhaseDiagram.LengthReduction

/-! Compactness of the ergodic family at fixed temperature, as used in
continuity/sphere.md, line 17, and continuity/quenched.md, line 3.
The uniform covariance estimate is needed only on this one family. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ}

theorem compact_of_reflections
    (hr : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      IsReflectionPositiveState μ.toMeasure) : CompactSpace (Family N β) := by
  let E := {μ : ProbabilityMeasure (SpinConfiguration N) | IsErgodicGibbsState β μ}
  have he : IsClosed E := by
    apply isClosed_of_closure_subset
    intro μ hμ
    have ht : IsTranslationInvariant μ :=
      closure_minimal (s := E) (fun _ h => h.2.1) (isClosed_translationInvariant N) hμ
    have hg : IsGibbsState β μ :=
      closure_minimal (s := E) (fun _ h => h.1) (isClosed_gibbs N β) hμ
    exact ergodic_of_smallCovariance ht hg (smallCovariance_of_mem_closure
      (closure_mono (s := E) (fun ν h => hr ν h) hμ))
  exact isCompact_iff_compactSpace.mp he.isCompact

theorem compact_of_length (hβ : 0 < β)
    (hl : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      ‖magnetization μ‖ = spontaneousMagnetization N β) : CompactSpace (Family N β) := by
  have hc := (maximalPhase_classifies_iff N hβ).mpr hl
  have he : Set.range (maximalPhase (N := N) hβ) =
      {μ : ProbabilityMeasure (SpinConfiguration N) | IsErgodicGibbsState β μ} :=
    Set.ext fun μ => (hc.ergodic μ).symm
  have hk := isCompact_range (continuous_maximalPhase N hβ)
  rw [he] at hk
  exact isCompact_iff_compactSpace.mp hk

theorem compact_of_equal_radius (hβ : 0 < β) (hl : ∀ ν μ : Family N β, radius ν = radius μ) :
    CompactSpace (Family N β) := by
  obtain ⟨ν,hν,hn⟩ := exists_ergodic_maximizer N β
  exact compact_of_length hβ fun μ hμ => (hl ⟨μ,hμ⟩ ⟨ν,hν⟩).trans hn

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
