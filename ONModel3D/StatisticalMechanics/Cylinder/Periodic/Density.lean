module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Weighted
import Mathlib.Tactic

/-! Passing from continuous tests to equality of measures, hence to
arbitrary measurable tests and events of the two layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} {D : Y → ℝ}

theorem density_integral (ν : Measure Y) (hd : Measurable D) (hp : ∀ y, 0 ≤ D y)
    (f : Y → ℝ) :
    (∫ y, f y ∂ν.withDensity (fun y => ENNReal.ofReal (D y))) = ∫ y, f y * D y ∂ν := by
  rw [integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,mul_comm]

theorem preserving_density [IsFiniteMeasure μ] [TopologicalSpace Y] [BorelSpace Y]
    [HasOuterApproxClosed Y] (hm : Measurable p) (hd : Measurable D) (hp : ∀ y, 0 ≤ D y)
    (hi : Integrable D ν)
    (he : ∀ f : Y → ℝ, Continuous f → (∫ x, f (p x) ∂μ) = ∫ y, f y * D y ∂ν) :
    MeasurePreserving p μ (ν.withDensity (fun y => ENNReal.ofReal (D y))) := by
  have : IsFiniteMeasure (ν.withDensity (fun y => ENNReal.ofReal (D y))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hm,ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_⟩
  rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
    density_integral _ hd hp]
  exact he f f.continuous

theorem test_density (h : MeasurePreserving p μ (ν.withDensity
    (fun y => ENNReal.ofReal (D y)))) (hd : Measurable D) (hp : ∀ y, 0 ≤ D y)
    {f : Y → ℝ} (hf : Measurable f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y * D y ∂ν := by
  rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,
    h.map_eq,density_integral _ hd hp]

theorem event_density (h : MeasurePreserving p μ (ν.withDensity
    (fun y => ENNReal.ofReal (D y)))) (hi : Integrable D ν) (hp : ∀ y, 0 ≤ D y)
    {S : Set Y} (hs : MeasurableSet S) :
    μ.real (p ⁻¹' S) = ∫ y in S, D y ∂ν := by
  rw [measureReal_def,h.measure_preimage hs.nullMeasurableSet,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hp),
    ENNReal.toReal_ofReal (integral_nonneg hp)]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
