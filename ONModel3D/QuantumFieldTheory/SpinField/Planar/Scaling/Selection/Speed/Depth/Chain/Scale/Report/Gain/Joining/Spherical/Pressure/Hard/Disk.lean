module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The supplied partition can be merged across generations. Each
merged window remains between zero and one in a single spherical cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

theorem density_integrable : Integrable density := by
  have hm : Measurable density := jacobian_measurable.const_mul _
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_of_nonneg (density_pos _).le]
  have hh := measure_lt_top law Set.univ
  rwa [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hh

theorem area_integral (z : Atlas.Space) (hz : ‖z‖ = 1) (hr : 0 < r) (hu : 4*r ≤ 1) :
    (∫ x in embed ⁻¹' Metric.ball z (4*r), density x) ≤ areaCost*(4*r)^3 := by
  let E := embed ⁻¹' Metric.ball z (4*r)
  have hh : MeasurableSet E := Atlas.embed_continuous.measurable measurableSet_ball
  have h := ball_bound z hz (by positivity : 0 < 4*r) hu
  have hi : IntegrableOn density E := density_integrable.integrableOn
  rw [law,withDensity_apply _ hh,
    ← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => (density_pos x).le)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg areaCost_pos.le (by positivity))).mp h

structure Disk (r : ℝ) (z : Atlas.Space) where
  w : Point 2 → ℝ
  measurable : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  upper : ∀ x, w x ≤ 1
  near : ∀ x, w x ≠ 0 → dist (embed x) z < 4*r

variable {z : Atlas.Space}

theorem Disk.integrable (d : Disk r z) :
    Integrable (fun x => d.w x * density x) := by
  have hm : Measurable density := jacobian_measurable.const_mul _
  refine density_integrable.mono' (d.measurable.mul hm).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (d.nonneg x) (density_pos x).le)]
  exact mul_le_of_le_one_left (density_pos x).le (d.upper x)

theorem Disk.mass (d : Disk r z) (hz : ‖z‖ = 1) (hr : 0 < r) (hu : 4*r ≤ 1) :
    (∫ x, d.w x * density x) ≤ areaCost * (4*r)^3 := by
  let E := embed ⁻¹' Metric.ball z (4*r)
  have hh : MeasurableSet E := Atlas.embed_continuous.measurable measurableSet_ball
  have he : Set.indicator E (fun x => d.w x * density x) =
      fun x => d.w x * density x := by
    ext x
    by_cases hx : x ∈ E
    · exact Set.indicator_of_mem hx _
    rw [Set.indicator_of_notMem hx,show d.w x = 0 from Classical.byContradiction fun hn =>
      hx (d.near x hn),zero_mul]
  refine le_trans ?_ (area_integral z hz hr hu)
  rw [← he,integral_indicator hh]
  exact integral_mono d.integrable.integrableOn density_integrable.integrableOn
    (fun x => mul_le_of_le_one_left (density_pos x).le (d.upper x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
