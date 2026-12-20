module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.DoubleCover
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The angular density on the index-two sublattice is the average of
the two lifted densities. We first prove an identity of measures, so
the choice of density on a null set does not matter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter
open scoped ENNReal

variable (e : Equiv.Perm (Fin 3))

theorem map_alias_density {f : FrequencyTorus → ℝ≥0∞} (hf : Measurable f) :
    (frequencyHaar.withDensity (f ∘ aliasFrequency e)).map (diagonalFrequency e) =
      (frequencyHaar.withDensity f).map (diagonalFrequency e) := by
  have hm := aliasFrequency_preserving e
  have he : (frequencyHaar.withDensity (f ∘ aliasFrequency e)).map (aliasFrequency e) =
      frequencyHaar.withDensity f := by
    rw [Function.comp_def,map_density_comp hm.measurable hf,hm.map_eq]
  rw [← he,Measure.map_map (continuous_diagonalFrequency e).measurable hm.measurable,
    show diagonalFrequency e ∘ aliasFrequency e = diagonalFrequency e from
      funext (diagonalFrequency_alias e)]

variable {ρ : ProbabilityMeasure FrequencyTorus}

abbrev diagonalLaw (ρ : ProbabilityMeasure FrequencyTorus) :=
  (frameLaw ρ (diagonalTransverse e) (diagonalNormal e)).toMeasure

theorem diagonalLaw_sum (hρ : ρ.toMeasure ≪ frequencyHaar) :
    frameHaar.withDensity (liftSum e (ρ.toMeasure.rnDeriv frequencyHaar)) =
      diagonalLaw e ρ + diagonalLaw e ρ := by
  have hm := diagonalFrequency_preserving e
  let f := ρ.toMeasure.rnDeriv frequencyHaar
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have h := map_density_comp (μ := frequencyHaar) hm.measurable (measurable_liftSum e hf)
  have he : (fun p => liftSum e f (diagonalFrequency e p)) = f + f ∘ aliasFrequency e :=
    funext (liftSum_apply e f)
  rw [hm.map_eq,he,withDensity_add_left hf,Measure.map_add _ _ hm.measurable,
    map_alias_density e hf] at h
  rw [← h,show frequencyHaar.withDensity f = ρ.toMeasure from
    Measure.withDensity_rnDeriv_eq _ _ hρ,diagonalFrequency_eq]
  simp only [diagonalLaw,frameLaw,ProbabilityMeasure.toMeasure_map]

theorem diagonal_density_ae (hρ : ρ.toMeasure ≪ frequencyHaar) :
    ∀ᵐ p ∂frequencyHaar,
      torusDensity ρ p + torusDensity ρ (aliasFrequency e p) =
        2 * frameDensity (diagonalLaw e ρ) (diagonalFrequency e p) := by
  let μ := diagonalLaw e ρ
  have h := Measure.rnDeriv_withDensity frameHaar (measurable_liftSum e
    (Measure.measurable_rnDeriv ρ.toMeasure frequencyHaar))
  rw [diagonalLaw_sum e hρ] at h
  have hd := (Measure.rnDeriv_add μ μ frameHaar).symm.trans h
  have ht := ρ.toMeasure.rnDeriv_lt_top frequencyHaar
  have hm := (diagonalFrequency_preserving e).quasiMeasurePreserving.tendsto_ae
  filter_upwards [ht,(aliasFrequency_preserving e).quasiMeasurePreserving.tendsto_ae.eventually ht,
    hm.eventually hd,hm.eventually (μ.rnDeriv_lt_top frameHaar)] with p hp hq he hf
  rw [Pi.add_apply,liftSum_apply] at he
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add hf.ne hf.ne,ENNReal.toReal_add hp.ne hq.ne,← two_mul] at hr
  exact hr.symm

theorem RegularSpectrum.diagonal_density {F : FrequencyTorus → ℝ}
    (h : RegularSpectrum ρ F) (hρ : ρ.toMeasure ≪ frequencyHaar) :
    ∀ᵐ p ∂frequencyHaar, F p + F (aliasFrequency e p) =
      2 * frameDensity (diagonalLaw e ρ) (diagonalFrequency e p) := by
  filter_upwards [diagonal_density_ae e hρ,h.density,
    (aliasFrequency_preserving e).quasiMeasurePreserving.tendsto_ae.eventually h.density]
    with p hp h1 h2
  rw [h1,h2,hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
