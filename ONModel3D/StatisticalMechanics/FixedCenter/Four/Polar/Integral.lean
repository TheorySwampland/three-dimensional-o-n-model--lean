module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar.Coordinates

/-! Integrating a path either in Cartesian time readings or in
the sequence of radii and angle changes. The product base measure carries
all the radial volume factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar

open Finset MeasureTheory PhaseDiagram
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {Δ : ℝ} {D : ℂ}

def joint (m : ℕ) (Δ : ℝ) (D : ℂ) : Measure ((Fin m → ℝ) × (Fin m → Circle)) :=
  (law m Δ D).map parts

instance joint_probability (m : ℕ) (Δ : ℝ) (D : ℂ) : IsProbabilityMeasure (joint m Δ D) :=
  (Measure.isProbabilityMeasure_map_iff measurable_parts.aemeasurable).mpr inferInstance

theorem parts_law (m : ℕ) (Δ : ℝ) (D : ℂ) : MeasurePreserving parts (law m Δ D) (joint m Δ D) :=
  ⟨measurable_parts, rfl⟩

theorem points_joint (m : ℕ) (Δ : ℝ) (D : ℂ) :
    MeasurePreserving (Function.uncurry points) (joint m Δ D) (law m Δ D) := by
  refine ⟨continuous_points.measurable, ?_⟩
  have he : Function.uncurry points ∘ parts = id (α := Fin m → ℂ) := funext points_parts
  rw [joint, Measure.map_map continuous_points.measurable measurable_parts, he, Measure.map_id]

theorem joint_eq (m : ℕ) (hΔ : 0 < Δ) (D : ℂ) :
    joint m Δ D = ((radii m).prod (XY.product (Fin m))).withDensity
      (fun p => ENNReal.ofReal (base Δ p.1 * weight Δ p.1 p.2 *
        tilt (m * Δ) D (last (points p.1 p.2)))) := by
  let F (p : (Fin m → ℝ) × (Fin m → Circle)) := density Δ D (points p.1 p.2)
  have hf : Continuous F := (continuous_density Δ D).comp continuous_points
  have he := Normal.preserving_density (parts_preserving m)
    (g := fun z => ENNReal.ofReal (density Δ D z)) hf.measurable.ennreal_ofReal
      (fun z => by simp only [F, points_parts])
  rw [joint, law_eq m hΔ, he.map_eq]
  simp only [F, density_points hΔ]

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable_points (F : (Fin m → ℂ) → E) :
    Integrable (fun p => F (points p.1 p.2)) ((radii m).prod (XY.product (Fin m))) ↔
      Integrable F := by
  refine ⟨fun h => ?_, (points_preserving m).integrable_comp_of_integrable⟩
  simpa only [Function.comp_def, points_parts] using
    (parts_preserving m).integrable_comp_of_integrable h

variable [NormedSpace ℝ E]

theorem integral_points {F : (Fin m → ℂ) → E} (hF : Integrable F) :
    (∫ z, F z) = ∫ T, ∫ ω, F (points T ω) ∂XY.product (Fin m) ∂radii m := by
  have hm := (points_preserving m).map_eq
  rw [← hm, integral_map continuous_points.measurable.aemeasurable
    (by rw [hm]; exact hF.aestronglyMeasurable)]
  exact integral_prod _ ((integrable_points F).mpr hF)

theorem integrable_law (hΔ : 0 < Δ) (D : ℂ) (F : (Fin m → ℂ) → E) :
    Integrable F (law m Δ D) ↔
      Integrable (fun p => (base Δ p.1 * weight Δ p.1 p.2 *
        tilt (m * Δ) D (last (points p.1 p.2))) • F (points p.1 p.2))
          ((radii m).prod (XY.product (Fin m))) := by
  rw [integrable_density hΔ, ← integrable_points]
  simp only [density_points hΔ]

theorem integral_law (hΔ : 0 < Δ) {F : (Fin m → ℂ) → E} (hF : Integrable F (law m Δ D)) :
    (∫ z, F z ∂law m Δ D) =
      ∫ T, ∫ ω, (base Δ T * weight Δ T ω * tilt (m * Δ) D (last (points T ω))) •
        F (points T ω) ∂XY.product (Fin m) ∂radii m := by
  rw [integral_density hΔ, integral_points ((integrable_density hΔ D F).mp hF)]
  simp only [density_points hΔ]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Polar
end
