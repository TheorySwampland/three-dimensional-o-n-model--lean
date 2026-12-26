module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Moment

/-! The mixture is both a Gaussian convolution and the law of a
translation of independent standard normals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T Ω : Type} [Fintype T] [DecidableEq T] [MeasurableSpace Ω]

open Five.Heat (noise)

variable {Y : Ω → T → ℝ}

omit [Fintype T] [DecidableEq T] in
theorem measurable_input (S : Finset T) (hY : Measurable Y) :
    Measurable (read S ∘ Y) :=
  (measurable_restrict (X := fun _ => ℝ) S).comp hY

omit [Fintype T] [DecidableEq T] in
theorem density_eq (S : Finset T) (ν : Measure Ω) (Y : Ω → T → ℝ) :
    density S ν Y = Five.Heat.density ν (read S ∘ Y) 1 := by
  funext x
  simp only [density, Five.Heat.density, phi_pdf, Function.comp_apply]

omit [Fintype T] [DecidableEq T] in
theorem law_eq (S : Finset T) (ν : Measure Ω) [IsFiniteMeasure ν] (hY : Measurable Y) :
    law S ν Y = Five.Heat.observed ν (read S ∘ Y) 1 := by
  rw [law, density_eq, Five.Heat.observed_density ν (measurable_input S hY) one_pos]

omit [Fintype T] [DecidableEq T] in
theorem preserving (S : Finset T) (ν : Measure Ω) [IsFiniteMeasure ν] (hY : Measurable Y) :
    MeasurePreserving (Five.Heat.read (read S ∘ Y) 1) (ν.prod (noise S)) (law S ν Y) :=
  ⟨Five.Heat.measurable_read (measurable_input S hY) _, (law_eq S ν hY).symm⟩

omit [Fintype T] [DecidableEq T] in
theorem preserving_shift (S : Finset T) (Y : T → ℝ) :
    MeasurePreserving (fun x => read S Y + (1:ℝ) • x) (noise S) (channel S Y) := by
  refine ⟨by fun_prop, ?_⟩
  rw [Five.Heat.map_noise, one_pow, Real.toNNReal_one]

omit [Fintype T] [DecidableEq T] in
theorem probability_of_measurable (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Measurable Y) : IsProbabilityMeasure (law S ν Y) := by
  rw [law_eq S ν hY]
  exact Five.Heat.probability_observed ν (measurable_input S hY) 1

omit [Fintype T] [DecidableEq T] in
theorem density_of_measurable (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Measurable Y) : Elliptic.Density (law S ν Y) (density S ν Y) := by
  unfold law
  rw [density_eq]
  exact ⟨rfl, Five.Heat.continuous_density ν (measurable_input S hY) 1,
    Five.Heat.density_pos ν (measurable_input S hY) one_pos⟩

omit [Fintype T] [DecidableEq T] in
theorem integral_law (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Measurable Y) {f : (S → ℝ) → ℝ} (hf : Measurable f) (hi : Integrable f (law S ν Y)) :
    (∫ x, f x ∂law S ν Y) = ∫ ω, ∫ x, f x ∂channel S (Y ω) ∂ν := by
  have hm := preserving S ν hY
  rw [← integral_preserving hm hi.aestronglyMeasurable]
  erw [integral_prod _ (hm.integrable_comp_of_integrable hi)]
  exact integral_congr_ae (ae_of_all _ fun ω =>
    integral_preserving (preserving_shift S (Y ω)) hf.aestronglyMeasurable)

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

omit [DecidableEq T] in
theorem probability (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Continuous Y) : IsProbabilityMeasure (law S ν Y) :=
  probability_of_measurable S ν hY.measurable

omit [DecidableEq T] in
theorem hasDensity (S : Finset T) (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hY : Continuous Y) : Elliptic.Density (law S ν Y) (density S ν Y) :=
  density_of_measurable S ν hY.measurable

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
