module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region

/-! Continuous integrals with an arbitrary Borel event on a fixed window.
The event is transferred to the reference law before varying the exterior. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set StatisticalMechanics CenterPlane
open PhaseDiagram
open scoped Topology

variable {D : Finset Site} {E : Set Config} {F : Config → ℝ}

private theorem on_pattern (hE : MeasurableSet[observed 2 (D : Set Site)] E)
    (hF : Continuous F) (β : ℝ) (σ : Config) :
    (∫ τ in E, F τ ∂(updateLaw β D σ).toMeasure) =
      ∫ η in (fillRegion D XY.aligned) ⁻¹' E,
        F (fillRegion D σ η) * conditionalDensity β D σ η ∂reference 2 D := by
  have hm := (continuous_fill D XY.aligned).measurable hE.1
  rw [← integral_indicator hE.1, updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill D σ).measurable.aemeasurable
      (hF.measurable.indicator hE.1).aestronglyMeasurable, integral_patternLaw,
    finiteExpectation, ← integral_div, ← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with η
  have h : fillRegion D σ η ∈ E ↔ fillRegion D XY.aligned η ∈ E := by
    apply hE.2
    intro x hx
    simp only [fillRegion, dite_eq_left (show x ∈ D from hx)]
  by_cases hx : fillRegion D XY.aligned η ∈ E <;>
    simp only [Set.indicator, mem_preimage, h, hx, ite_true,
      ite_false, conditionalDensity, mul_div_assoc, zero_mul, zero_div]

theorem continuous_update_event (hE : MeasurableSet[observed 2 (D : Set Site)] E)
    (hF : Continuous F) (β : ℝ) :
    Continuous fun σ => ∫ τ in E, F τ ∂(updateLaw β D σ).toMeasure := by
  let B := fillRegion D XY.aligned ⁻¹' E
  let W (σ : Config) (η : Pattern 2 D) :=
    F (fillRegion D σ η) * conditionalDensity β D σ η
  have hc : Continuous W.uncurry :=
    (hF.comp (continuous_fillRegion D)).mul
      ((continuous_conditionalDensity 2 D).comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))
  simp_rw [on_pattern hE hF]
  simpa only [Measure.restrict_univ, W, B] using!
    continuous_parametric_integral_of_continuous (μ := (reference 2 D).restrict B)
      (f := W) hc isCompact_univ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
