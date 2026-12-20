module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedNetwork
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueNetwork

/-! On a translation-invariant event the expected red and blue counts
each scale by the mass of that event. Thus cancellation on any such event
of positive probability suffices to identify the two spin energies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {β : ℝ} {s : Set Network}

theorem networkLaw_bond_event (hβ : 0 ≤ β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ).toMeasure] s) (e : LatticeBond) :
    Integrable (fun ω : Network => bondExcess e (readPair ω.1)) (networkLaw hβ).toMeasure ∧
      (∫ ω in s, bondExcess e (readPair ω.1) ∂(networkLaw hβ).toMeasure) =
        (networkLaw hβ).toMeasure.real s *
          (β * (readings (plusState β) (bondValue 2 e) - readings (freeState β) (bondValue 2 e))) := by
  have hr := (networkLaw_red hβ).integrable_comp_of_integrable (limitLaw_count .red hβ e).1
  have hb := (networkLaw_blue hβ).integrable_comp_of_integrable (limitLaw_count .blue hβ e).1
  refine ⟨hr.sub hb,?_⟩
  simp only [Function.comp_def] at hr hb
  unfold bondExcess readPair
  rw [integral_sub hr.integrableOn hb.integrableOn,networkLaw_red_count hβ hs hi,
    networkLaw_blue_count hβ hs hi,← mul_sub,← mul_sub]

theorem networkLaw_excess_event (hβ : 0 ≤ β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ).toMeasure] s) (x : Site) :
    (∫ ω in s, excess x (readPair ω.1) ∂(networkLaw hβ).toMeasure) =
      (networkLaw hβ).toMeasure.real s *
        (β * (meanBondSum (plusState β) - meanBondSum (freeState β))) := by
  have h (i : Fin 3) := networkLaw_bond_event hβ hs hi (x,i)
  unfold excess
  rw [integral_finsetSum _ (fun i _ => (h i).1.integrableOn),
    meanBondSum_eq (plus_stationary hβ) x,meanBondSum_eq (freeState_stationary hβ) x,
    ← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).2

theorem equal_energy_of_event (hβ : 0 < β) (hs : MeasurableSet s)
    (hi : ∀ a : Site, shiftNetwork a ⁻¹' s =ᵐ[(networkLaw hβ.le).toMeasure] s)
    (hp : 0 < (networkLaw hβ.le).toMeasure.real s)
    (hz : (∫ ω in s, excess 0 (readPair ω.1) ∂(networkLaw hβ.le).toMeasure) = 0) :
    meanBondSum (freeState β) = meanBondSum (plusState β) := by
  rw [networkLaw_excess_event hβ.le hs hi,mul_eq_zero,or_iff_right hp.ne',
    mul_eq_zero,or_iff_right hβ.ne',sub_eq_zero] at hz
  exact hz.symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
