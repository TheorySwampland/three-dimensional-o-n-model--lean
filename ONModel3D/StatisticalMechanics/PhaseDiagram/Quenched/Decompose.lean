module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! An integral decomposition for the compact family of ergodic phases,
continuity/quenched.md, lines 80–95. As in `phaseMixture_exists`, we work
in the space of continuous readings. Here the parameter space is arbitrary,
and the barycenter is only needed on continuous tests. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_ergodic_mixture {A : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (f : A → ProbabilityMeasure (SpinConfiguration N))
    (hc : Continuous f) (he : ∀ ν, IsErgodicGibbsState β ν → ∃ a, f a = ν)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    ∃ π : ProbabilityMeasure A, ∀ F : C(SpinConfiguration N,ℝ),
      (∫ σ, F σ ∂μ.toMeasure) = ∫ a, (∫ σ, F σ ∂(f a).toMeasure) ∂π.toMeasure := by
  let L (π : ProbabilityMeasure A) (F : C(SpinConfiguration N,ℝ)) :=
    ∫ a, readings (f a) F ∂π.toMeasure
  have hF (F : C(SpinConfiguration N,ℝ)) : Continuous fun a => readings (f a) F :=
    (ProbabilityMeasure.continuous_integral_continuousMap F).comp hc
  have hL : Continuous L :=
    continuous_pi fun F => ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,hF F⟩ : C(A,ℝ))
  have hcv : Convex ℝ (Set.range L) := by
    rintro _ ⟨π,rfl⟩ _ ⟨ρ,rfl⟩ a b ha hb hab
    refine ⟨pairLaw π ρ ha hb hab, ?_⟩
    funext F
    exact integral_pairLaw π ρ ha hb hab (hF F)
  let S := readings '' {ν : ProbabilityMeasure (SpinConfiguration N) |
    IsTranslationInvariant ν ∧ IsGibbsState β ν}
  have hS : IsCompact S := (isCompact_stationary_gibbs N β).image (continuous_readings N)
  have hEx : Set.extremePoints ℝ S ⊆ Set.range L := by
    intro y hy
    obtain ⟨ν,⟨hν,gν⟩,rfl⟩ := hy.1
    obtain ⟨a,rfl⟩ := he ν (ergodic_of_extreme_readings hν gν hy)
    refine ⟨⟨Measure.dirac a, inferInstance⟩, ?_⟩
    funext F
    exact integral_dirac (fun t => readings (f t) F) a
  have hsub : S ⊆ Set.range L := by
    rw [← closure_convexHull_extremePoints hS (convex_stationary_readings N β)]
    exact closure_minimal (convexHull_min hEx hcv) (isCompact_range hL).isClosed
  obtain ⟨π,hπ⟩ := hsub (show readings μ ∈ S from ⟨μ,⟨ht,hg⟩,rfl⟩)
  exact ⟨π, fun F => congrFun hπ.symm F⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
