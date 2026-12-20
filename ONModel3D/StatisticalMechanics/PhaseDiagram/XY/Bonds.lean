module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.TiltLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.BondLaw

/-! A stationary Gibbs law attaining the aligned mean energy has the same
joint law of all nearest-neighbour inner products as the aligned state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {Λ : Finset Site} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem bond_le_plusLaw (hβ : 0 ≤ β) (hg : IsGibbsState β μ) {e : LatticeBond}
    (he : e ∈ incidentBonds Λ) :
    readings μ (bondValue 2 e) ≤ readings (plusLaw β Λ) (bondValue 2 e) := by
  have h (σ : SpinConfiguration 2) :
      readings (updateLaw β Λ σ) (bondValue 2 e) ≤ readings (plusLaw β Λ) (bondValue 2 e) := by
    have hb := gap_nonneg (bondCharge Λ) (fun _ => hβ) (bondPhase Λ σ) ⟨e,he⟩
    rw [gap_bond] at hb
    exact sub_nonneg.mp hb
  rw [gibbs_reading hg Λ]
  simpa using integral_mono (integrable_update_reading _ _ _ μ) (integrable_const _) h

theorem bond_le_plus (hβ : 0 ≤ β) (hg : IsGibbsState β μ) (e : LatticeBond) :
    readings μ (bondValue 2 e) ≤ readings (plusState β) (bondValue 2 e) := by
  refine ge_of_tendsto (((continuous_readings_test _).tendsto _).comp
    (tendsto_plusLaw hβ eventually_subset_box)) ?_
  filter_upwards [eventually_incident {e}] with r hr
  exact bond_le_plusLaw hβ hg (hr (Finset.mem_singleton_self e))

theorem meanBondSum_le_plus (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) : meanBondSum μ ≤ meanBondSum (plusState β) := by
  rw [meanBondSum_eq ht 0,meanBondSum_eq (plus_stationary hβ) 0]
  exact Finset.sum_le_sum fun _ _ => bond_le_plus hβ hg _

theorem bond_eq_of_sum (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hs : meanBondSum μ = meanBondSum (plusState β))
    (e : LatticeBond) :
    readings μ (bondValue 2 e) = readings (plusState β) (bondValue 2 e) := by
  rw [meanBondSum_eq ht e.1,meanBondSum_eq (plus_stationary hβ) e.1] at hs
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => bond_le_plus hβ hg (e.1,i))).mp hs
    e.2 (Finset.mem_univ _)

theorem bondLaw_eq_of_bonds (hβ : 0 < β) (hg : IsGibbsState β μ)
    (he : ∀ e, readings μ (bondValue 2 e) = readings (plusState β) (bondValue 2 e)) :
    bondLaw μ = bondLaw (plusState β) :=
  bondLaw_eq_of_tilt hβ fun _ _ hd => tilt_eq_of_bond_eq hβ.le hg (fun e _ => he e) hd

theorem bondLaw_eq_of_sum (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hs : meanBondSum μ = meanBondSum (plusState β)) :
    bondLaw μ = bondLaw (plusState β) :=
  bondLaw_eq_of_bonds hβ hg (bond_eq_of_sum hβ.le ht hg hs)

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
