module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Curvature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact curvature profile of the source. An averaged first component
with support of radius two in the new coordinates replaces a point
insertion. The same change of coordinates acts on the background. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Critical.Interaction MeasureTheory Filter Real Set
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology

variable {μ : FieldLaw 2} {c Δ s : ℝ}

def response (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hs : s ∈ Ioc (0:ℝ) 1) :=
  (∫ x, sensor c Δ ⟨hs.1.le,hs.2⟩ x * exp (background hu hs.1 x) ∂μ.toMeasure) /
    (∫ x, exp (background hu hs.1 x) ∂μ.toMeasure) / flatMass s

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hz in
theorem measurable_whole : Measurable (whole hu) :=
  (Lp.stronglyMeasurable _).measurable.add ((Lp.stronglyMeasurable _).measurable.comp hz.measurable)

include h hΔ hz

theorem local_integral (hs : s ∈ Ioc (0:ℝ) 1) :
    (∫ x, sensor c Δ ⟨hs.1.le,hs.2⟩ x * exp (background hu hs.1 x) ∂μ.toMeasure) =
      size Δ s * ∫ x, patch hu s 0 x * exp (size Δ s * whole hu x) ∂μ.toMeasure := by
  have he := measurable_whole hu hz
  have hf := (Lp.stronglyMeasurable (patch hu s 0)).measurable
  rw [← stretch_integral h hs.1 (f := fun x => patch hu s 0 x *
    exp (size Δ s * whole hu x)) (by fun_prop),← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [patch_rescaled hu hΔ h hs] with x hx
  rw [← hx,mul_assoc]
  rfl

include hm

theorem background_partition (hs : 0 < s) :
    (∫ x, exp (background hu hs x) ∂μ.toMeasure) = exp (free hu (size Δ s)) := by
  rw [exp_free hu hm hΔ hz]
  exact stretch_integral h hs (f := fun x => exp (size Δ s * whole hu x))
    (measurable_const.mul (measurable_whole hu hz)).exp

theorem exponential_sensor (hs : s ∈ Ioc (0:ℝ) 1) :
    Integrable (fun x => sensor c Δ ⟨hs.1.le,hs.2⟩ x * exp (background hu hs.1 x))
      μ.toMeasure := by
  exact (valued_mem hu (flatTest Δ ⟨hs.1.le,hs.2⟩)).integrable_mul
    ((whole_square hu hm hΔ hz (size Δ s)).comp_measurePreserving (stretch_preserving h hs.1))

theorem profile_eq (hc : Stress.ConformalLaw (μ.map fun x => c • x) Δ)
    (hs : s ∈ Ioc (0:ℝ) 1) :
    profile (free hu) (3-Δ) s =
      ((∫ a, weight 3 a) / (2*π^2)) * (3-Δ) * response hu hs := by
  change s^(3/2:ℝ) * ((3-Δ) * size Δ s * deriv (free hu) (size Δ s)) /
    (2*π^2) = _
  rw [(patch_deriv hu hm hΔ hz hc (size Δ s) hs.1).deriv,response,
    local_integral hu hΔ h hz hs,background_partition hu hm hΔ h hz hs.1,capMass_scale hs]
  have ha := (rpow_pos_of_pos hs.1 (3/2:ℝ)).ne'
  have hb := (flatMass_pos ⟨hs.1.le,hs.2⟩).ne'
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
