module

public import ONModel3D.StatisticalMechanics.Layer
public import ONModel3D.StatisticalMechanics.Approximation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Haar

/-! From conditional approximation on a slab to identification of a pure,
internally invariant Gibbs law. The finite-patch reconstruction estimate is
an explicit input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open PhaseDiagram

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {e : Spin N} {E : Set ℝ} {k : Fin 3} {a : ℤ} {m : ℕ}

/-- It suffices to approximate internally invariant continuous tests of two
adjacent layers, after one Gibbs update on a finite patch of the slab. -/
def SlabApproximation (β : ℝ) (e : Spin N) (E : Set ℝ) (k : Fin 3) (a : ℤ) (m : ℕ) : Prop :=
  ∀ S : Finset Site, (S : Set Site) ⊆ layers k a (a+1) → ∀ F : C(Pattern N S,ℝ),
    (∀ (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (η : Pattern N S), F (rotatePattern U S η) = F η) →
      HasAxisApproximation β e E (slab k a m) (observe F)

theorem average_eq_of_slab (hβ : 0 < β) (hE : MeasurableSet E)
    (ha : SlabApproximation β e E k a m) (hμ : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hm : AxisMomentsAgree e E (slab k a m) μ ν) :
    orthogonalAverage μ = orthogonalAverage ν := by
  apply eq_of_two_layers hβ (gibbs_orthogonalAverage hμ) (gibbs_orthogonalAverage hν) k a
  intro S hs F
  rw [← integral_averageTest, ← integral_averageTest]
  have hc := (observe (averageTest F)).continuous
  exact hm.integral_eq hμ hν hE
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ha S hs _ (averageTest_rotate F))

theorem eq_of_slab_moments (hβ : 0 < β) (hE : MeasurableSet E)
    (ha : SlabApproximation β e E k a m) (hν : IsPureGibbsState β ν)
    (hi : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = ν)
    (μ : ProbabilityMeasure (SpinConfiguration N)) (hμ : IsGibbsState β μ)
    (hm : AxisMomentsAgree e E (slab k a m) μ ν) : μ = ν := by
  obtain ⟨ρ,hρ,he⟩ := hν.1
  have hg : IsGibbsState β ν := (ProbabilityMeasure.toMeasure_injective he) ▸ hρ
  exact eq_of_pure_average hμ hν
    ((average_eq_of_slab hβ hE ha hμ hg hm).trans (orthogonalAverage_eq_self hi))

end QFTModel.ONModel3D.StatisticalMechanics
end
