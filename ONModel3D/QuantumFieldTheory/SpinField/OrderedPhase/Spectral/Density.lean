module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.DensityCriterion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.Conditional

/-! Conditional one-dimensional spectra determine an absolutely continuous
law on the three-torus and a regular representative of its density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral

open MeasureTheory Filter Critical

variable {G : Site → ℝ} {ρ : ProbabilityMeasure FrequencyTorus}

theorem RegularInput.axis_ac (hρ : RegularInput G ρ) (i : Fin 3) :
    ρ.toMeasure.map (fun p => (p i,removeAxis i p)) ≪
      phaseHaar.prod (ρ.toMeasure.map (removeAxis i)) := by
  have h := (hρ.axis i).absolutelyContinuous hρ
  simp only [frameLaw,ProbabilityMeasure.toMeasure_map,frequencyFrame_axis] at h
  have hmap := h.map measurable_swap
  have hm := (measurable_removeAxis i).prodMk (measurable_pi_apply i)
  rw [Measure.map_map measurable_swap hm,Measure.prod_swap,Measure.fst,
    Measure.map_map measurable_fst hm] at hmap
  exact hmap

theorem RegularInput.absolutelyContinuous (hρ : RegularInput G ρ) :
    ρ.toMeasure ≪ frequencyHaar :=
  absolutelyContinuous_of_axis hρ.axis_ac

theorem RegularInput.angular_slices (hρ : RegularInput G ρ) (i : Fin 3) :
    ∀ᵐ q ∂torusHaar (Fin 2),
      HasAngularProfile (fun t => torusDensity ρ ((axisSplit i).symm (q,t))) := by
  filter_upwards [(hρ.axis i).angular_profile hρ,
    Measure.ae_ae_of_ae_prod (axis_density_ae ρ i)] with q hq he
  obtain ⟨g,hg,hdec,hinc,hg'⟩ := hq
  refine ⟨g,hg,hdec,hinc,?_⟩
  filter_upwards [he,hg'] with t h1 h2
  exact h1.trans h2

theorem RegularInput.compare_axis (hρ : RegularInput G ρ) (i : Fin 3) :
    ∀ᵐ z ∂frequencyHaar.prod phaseHaar,
      torusDensity ρ z.1 ≤ torusDensity ρ (Function.update z.1 i z.2) * angleRatio (z.1 i) z.2 :=
  compare_axis_of_slices i (hρ.angular_slices i)

theorem RegularInput.compare_ae (hρ : RegularInput G ρ) :
    ∀ᵐ z ∂frequencyHaar.prod frequencyHaar,
      torusDensity ρ z.1 ≤ torusDensity ρ z.2 * frequencyRatio z.1 z.2 :=
  compare_ae_of_axis hρ.compare_axis

theorem RegularInput.regularSpectrum (hρ : RegularInput G ρ) :
    ∃ F, RegularSpectrum ρ F :=
  regularSpectrum_of_compare_ae hρ.compare_ae

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral
end
