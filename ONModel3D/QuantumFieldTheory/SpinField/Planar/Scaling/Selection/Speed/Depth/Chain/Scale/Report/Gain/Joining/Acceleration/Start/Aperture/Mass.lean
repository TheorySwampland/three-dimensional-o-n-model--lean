module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Place
import Mathlib.Tactic.Positivity

/-! The cubic chart density gives the exact real area on every measurable piece of the sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
local notation "ρ" => QFTInfra.Foundation.radius
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

open Spherical
open Spherical.Atlas (area area_apply chart_change chart_continuous change openDomain)
open Spherical.Mixed (scale)
open Metric
open scoped ENNReal

variable {z w : Atlas.Space} {E : Set Atlas.Space}
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hE : MeasurableSet E)
    (hx : x ∈ openDomain z w) (hy : y ∈ openDomain z w)

theorem unit_cubed : Continuous (fun y : Vector => unit y ^ 3) := by
  unfold unit
  exact (continuous_const.div (continuous_const.add (continuous_radius.pow 2))
    (fun _ => (add_pos_of_pos_of_nonneg (by norm_num) (sq_nonneg _)).ne')).pow 3

include hz hE in
theorem mass_finite : IntegrableOn (fun y => unit y ^ 3) (chart z ⁻¹' E) := by
  refine ⟨unit_cubed.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (.of_forall fun x => (pow_pos (unit_pos x) 3).le)).mpr ?_⟩
  have h := measure_lt_top area E
  rw [area_apply hz hE] at h
  exact h

include hz hE in
theorem mass_eq : ∫ y in chart z ⁻¹' E, unit y ^ 3 = area.real E := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x => (pow_pos (unit_pos x) 3).le)
    unit_cubed.measurable.aestronglyMeasurable,measureReal_def,area_apply hz hE]
  rfl

include hz in
theorem mass_pos (ho : IsOpen E) (hx : chart z x ∈ E) : 0 < area.real E := by
  rw [← mass_eq hz ho.measurableSet]
  have h : 0 < volume (chart z ⁻¹' E) :=
    (ho.preimage (chart_continuous _)).measure_pos _ ⟨x,hx⟩
  rw [integral_pos_iff_support_of_nonneg (fun y => (pow_pos (unit_pos y) 3).le)
    (mass_finite hz ho.measurableSet)]
  have hs : Function.support (fun y => unit y ^ 3) = Set.univ :=
    Set.eq_univ_of_forall fun y => (pow_pos (unit_pos y) 3).ne'
  rwa [hs,Measure.restrict_apply_univ]

def normalized (z : Atlas.Space) (E : Set Atlas.Space) (y : Vector) :=
  (chart z ⁻¹' E).indicator (fun x => unit x ^ 3 * (area.real E)⁻¹) y

include hz hE in
theorem normalized_finite : Integrable (normalized z E) :=
  (integrable_indicator_iff ((chart_continuous z).measurable hE)).mpr
    ((mass_finite hz hE).mul_const _)

include hz hE in
theorem normalized_one (hp : 0 < area.real E) : ∫ y, normalized z E y = 1 := by
  unfold normalized
  rw [integral_indicator ((chart_continuous z).measurable hE),integral_mul_const,
    mass_eq hz hE,mul_inv_cancel₀ hp.ne']

include hz hw hy in
theorem normalized_change (E : Set Atlas.Space) :
    (scale z w y).val ^ 3 * normalized w E (change z w y) = normalized z E y := by
  simp only [normalized,Set.indicator,Set.mem_preimage,chart_change hz hw hy]
  split
  · rw [← mul_assoc,← mul_pow]
    change (unit y / unit (change z w y) * unit (change z w y)) ^ 3 * _ = _
    rw [div_mul_cancel₀ _ (unit_pos _).ne']
  exact mul_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
