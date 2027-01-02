module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.IntegralBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Embed
import Mathlib.Tactic.Positivity

/-! Use the physical stereographic embedding, including its translation
by the midpoint of the two original lattice sites. The reference density
has finite, strictly positive mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open MeasureTheory Set Metric
open QFTInfra.Foundation (Point)
open Network.Volume (unitVolume unitVolume_pos)
open Atlas (area north north_norm embed embed_norm embed_continuous origin jac)
open scoped ENNReal Topology Classical

variable {n m : ℕ} {r t : ℝ}

def jacobian (x : Point 2) := (Atlas.unit (x-origin))^3

theorem jacobian_pos (x : Point 2) : 0 < jacobian x :=
  pow_pos (Atlas.unit_pos _) _

theorem jacobian_measurable : Measurable jacobian :=
  (Atlas.unit_smooth.continuous.measurable.comp (measurable_id.sub measurable_const)).pow_const 3

def surface : Measure (Point 2) := volume.withDensity (fun x => ENNReal.ofReal (jacobian x))

theorem surface_apply {E : Set Atlas.Space} (he : MeasurableSet E) :
    surface (embed ⁻¹' E) = area E := by
  let B := (Atlas.chart north) ⁻¹' E
  have hB : MeasurableSet B := (Atlas.chart_continuous north).measurable he
  have hm := measurePreserving_sub_right (volume : Measure (Point 2)) origin
  have h := lintegral_map (μ := (volume : Measure (Point 2)))
    (Atlas.Gap.jac_measurable.indicator hB) hm.measurable
  rw [hm.map_eq,lintegral_indicator hB] at h
  rw [surface,withDensity_apply _ (embed_continuous.measurable he),
    ← lintegral_indicator (embed_continuous.measurable he),Atlas.area_apply north_norm he]
  refine Eq.trans ?_ h.symm
  apply lintegral_congr
  intro x
  by_cases hx : embed x ∈ E
  · rw [indicator_of_mem (show x ∈ embed ⁻¹' E from hx),
      indicator_of_mem (show x-origin ∈ B from hx)]
    rfl
  rw [indicator_of_notMem (show x ∉ embed ⁻¹' E from hx),
    indicator_of_notMem (show x-origin ∉ B from hx)]

theorem total : surface univ = area univ := by
  simpa only [preimage_univ] using surface_apply MeasurableSet.univ

instance : IsFiniteMeasure surface := ⟨total.trans_lt (measure_lt_top _ _)⟩

theorem mass_pos : 0 < surface.real univ := by
  have h : surface univ ≠ 0 := by
    rw [surface,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    intro hz
    obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff jacobian_measurable.ennreal_ofReal).mp hz).exists
    exact (ENNReal.ofReal_pos.mpr (jacobian_pos x)).ne' hx
  exact ENNReal.toReal_pos h (measure_ne_top _ _)

def density (x : Point 2) := (surface.real univ)⁻¹ * jacobian x

theorem density_pos (x : Point 2) : 0 < density x :=
  mul_pos (inv_pos.mpr mass_pos) (jacobian_pos x)

theorem density_measurable : Measurable (fun x => ENNReal.ofReal (density x)) :=
  (jacobian_measurable.const_mul _).ennreal_ofReal

def law : Measure (Point 2) := volume.withDensity (fun x => ENNReal.ofReal (density x))

theorem law_apply {E : Set (Point 2)} (he : MeasurableSet E) :
    law E = ENNReal.ofReal ((surface.real univ)⁻¹) * surface E := by
  rw [law,surface,withDensity_apply _ he,withDensity_apply _ he]
  change _ = ENNReal.ofReal ((surface.real univ)⁻¹) * _
  rw [← lintegral_const_mul _ jacobian_measurable.ennreal_ofReal]
  exact lintegral_congr fun _ => ENNReal.ofReal_mul (inv_nonneg.mpr mass_pos.le)

instance : IsProbabilityMeasure law := by
  constructor
  rw [law_apply MeasurableSet.univ,← ofReal_measureReal (measure_ne_top surface univ),← ENNReal.ofReal_mul
    (inv_nonneg.mpr mass_pos.le),inv_mul_cancel₀ mass_pos.ne',ENNReal.ofReal_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
