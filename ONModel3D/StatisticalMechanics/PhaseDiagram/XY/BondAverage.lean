module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Bonds
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Stabilizer

/-! Recover the law of every orthogonally invariant continuous observable
from the nearest-neighbour inner products. Compact sublevel sets have
closed images, so no measurable choice of a representative is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β γ : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration 2)}

def Invariant (F : C(SpinConfiguration 2,ℝ)) : Prop :=
  ∀ (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ : SpinConfiguration 2), F (rotateConfig U σ) = F σ

theorem invariant_sublevel (hg : IsGibbsState β μ)
    {F : C(SpinConfiguration 2,ℝ)} (hf : Invariant F) (a : ℝ) :
    μ.toMeasure.map F (Set.Iic a) = bondLaw μ (bondField 2 '' (F ⁻¹' Set.Iic a)) := by
  have hc : IsClosed (bondField 2 '' (F ⁻¹' Set.Iic a)) :=
    (((isClosed_Iic.preimage F.continuous).isCompact).image (bondField 2).continuous).isClosed
  rw [bondLaw,Measure.map_apply F.measurable measurableSet_Iic,
    Measure.map_apply (bondField 2).measurable hc.measurableSet]
  apply measure_congr
  filter_upwards [ae_squareRegular hg] with σ hσ
  constructor
  · exact fun hs => ⟨σ,hs,rfl⟩
  · rintro ⟨τ,hτ,he⟩
    obtain ⟨U,rfl⟩ := hσ.recover he
    change F (rotateConfig U σ) ≤ a at hτ
    rwa [hf U σ] at hτ

theorem map_eq_of_bondLaw (hg : IsGibbsState β μ) (hh : IsGibbsState γ ν)
    (he : bondLaw μ = bondLaw ν) {F : C(SpinConfiguration 2,ℝ)} (hf : Invariant F) :
    μ.toMeasure.map F = ν.toMeasure.map F := by
  apply Measure.ext_of_Iic
  intro a
  rw [invariant_sublevel hg hf,invariant_sublevel hh hf,he]

theorem readings_eq_of_bondLaw (hg : IsGibbsState β μ) (hh : IsGibbsState γ ν)
    (he : bondLaw μ = bondLaw ν) {F : C(SpinConfiguration 2,ℝ)} (hf : Invariant F) :
    readings μ F = readings ν F := by
  have h := congrArg (fun ρ : Measure ℝ => ∫ x, x ∂ρ) (map_eq_of_bondLaw hg hh he hf)
  simpa only [readings,integral_map F.measurable.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x) _ from continuous_id.aestronglyMeasurable)] using h

theorem average_eq_of_bondLaw (hg : IsGibbsState β μ) (hh : IsGibbsState γ ν)
    (he : bondLaw μ = bondLaw ν) : orthogonalAverage μ = orthogonalAverage ν := by
  apply ext_of_observe
  intro S F
  rw [← integral_averageTest,← integral_averageTest]
  exact readings_eq_of_bondLaw hg hh he (F := observe (averageTest F))
    fun U σ => averageTest_rotate F U (fun i => σ i.val)

theorem average_eq_of_bonds (hβ : 0 < β) (hg : IsGibbsState β μ)
    (he : ∀ e, readings μ (bondValue 2 e) = readings (plusState β) (bondValue 2 e)) :
    orthogonalAverage μ = orthogonalAverage (plusState β) :=
  average_eq_of_bondLaw hg (plus_gibbs β) (bondLaw_eq_of_bonds hβ hg he)

theorem average_eq_of_sum (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hs : meanBondSum μ = meanBondSum (plusState β)) :
    orthogonalAverage μ = orthogonalAverage (plusState β) :=
  average_eq_of_bondLaw hg (plus_gibbs β) (bondLaw_eq_of_sum hβ ht hg hs)

theorem uniqueIsotropic_of_sum (hβ : 0 < β)
    (hs : ∀ μ : ProbabilityMeasure (SpinConfiguration 2), IsTranslationInvariant μ →
      IsGibbsState β μ → meanBondSum μ = meanBondSum (plusState β)) :
    UniqueIsotropic 2 β := by
  apply (uniqueIsotropic_iff_orbit (plus_ergodic hβ.le)).mpr
  intro μ hμ
  exact orbit_of_average hμ (plus_ergodic hβ.le)
    (average_eq_of_sum hβ hμ.2.1 hμ.1 (hs μ hμ.2.1 hμ.1))


theorem eq_plus_of_bonds (hβ : 0 < β) (hg : IsGibbsState β μ) (hi : IsIsotropic (plusState β))
    (he : ∀ e, readings μ (bondValue 2 e) = readings (plusState β) (bondValue 2 e)) :
    μ = plusState β :=
  eq_of_pure_average hg (plus_pure hβ.le)
    ((average_eq_of_bonds hβ hg he).trans (orthogonalAverage_eq_self hi))

theorem gibbs_unique_iff_bonds (hβ : 0 < β) (hi : IsIsotropic (plusState β)) :
    {μ : ProbabilityMeasure (SpinConfiguration 2) | IsGibbsState β μ}.Subsingleton ↔
      ∀ μ : ProbabilityMeasure (SpinConfiguration 2), IsGibbsState β μ →
        ∀ e, readings μ (bondValue 2 e) = readings (plusState β) (bondValue 2 e) := by
  constructor
  · intro hu μ hg e
    rw [show μ = plusState β from hu hg (plus_gibbs β)]
  · intro h
    exact Set.subsingleton_of_forall_eq (plusState β) fun μ hg =>
      eq_plus_of_bonds hβ hg hi (h μ hg)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
