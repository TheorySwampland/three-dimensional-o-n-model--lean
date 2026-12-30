module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Round
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The diagonal test uses the same smooth sensor as the lattice
point. Its probability measure is supported in the unit ball. A
change of variables transfers the sensor radius to a translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Equator.Quiet.Profile.Insertion (kernel kernel_zero kernel_smooth kernel_compact)
open Insertion (kernel_nonneg kernel_integrable kernel_measurable kernel_unit)
open scoped ContDiff

def sensor : Measure (Point 2) := volume.withDensity (fun x => ENNReal.ofReal (kernel 1 x))

def probe (h : ℝ) (q z : Point 2) := kernel h (z - q)

instance : IsProbabilityMeasure sensor := by
  constructor
  rw [sensor, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (kernel_integrable one_pos)
      (.of_forall (kernel_nonneg one_pos)), kernel_unit one_pos, ENNReal.ofReal_one]

theorem sensor_inside : ∀ᵐ x ∂sensor, ‖x‖ ≤ 1 := by
  rw [sensor, ae_withDensity_iff (kernel_measurable 1).ennreal_ofReal]
  filter_upwards with x hx
  by_contra! hn
  rw [kernel_zero one_pos hn.le, ENNReal.ofReal_zero] at hx
  exact hx rfl

theorem integral_sensor (f : Point 2 → ℝ) :
    (∫ x, f x ∂sensor) = ∫ x, kernel 1 x * f x := by
  rw [sensor, integral_withDensity_eq_integral_toReal_smul
    (kernel_measurable 1).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (kernel_nonneg one_pos _), smul_eq_mul]

variable {h : ℝ}

theorem probe_smooth (hh : 0 < h) (q : Point 2) : SmoothTest (probe h q) := by
  obtain ⟨B, hB⟩ := (kernel_smooth h).continuous.bounded_above_of_compact_support (kernel_compact hh)
  exact ⟨(kernel_smooth h).comp (contDiff_id.sub contDiff_const),
    B, fun z => by rw [← Real.norm_eq_abs]; exact hB (z-q)⟩

theorem integral_probe (hh : 0 < h) (f : Point 2 → ℝ) (z : Point 2) :
    (∫ q, f q * probe h q z) = ∫ t, f (z - h • t) ∂sensor := by
  let g (x : Point 2) := f (z - x) * kernel h x
  have he : (∫ q, f q * probe h q z) = ∫ x, g x := by
    rw [← integral_sub_left_eq_self g volume z]
    simp only [g, probe, sub_sub_cancel]
  have hs := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Point 2))
    (fun t => g (h • t)) hh.le
  simp only [smul_inv_smul₀ hh.ne', show Module.finrank ℝ (Point 2) = 3 by simp [Point],
    smul_eq_mul] at hs
  rw [he, hs, ← integral_const_mul, integral_sensor]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [g, kernel, inv_smul_smul₀ hh.ne', one_pow, one_mul, inv_one, one_smul, mul_inv]
  field_simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
