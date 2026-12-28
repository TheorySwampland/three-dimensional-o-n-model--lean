module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Zoom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Separation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Basic

/-! Transport smearings in the continuum law itself. The comparison
between the reference unit and the moving unit is the measured ratio
of two-point profiles. No equality of lattice temperatures is used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence

open Critical Collision QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Infrared (resize resize_apply moment_spatial zoom)
open Reheat (profile)

variable {k : ℕ} {x : Point 2} {r s : ℝ} {P : FieldLaw 2}

theorem resize_bump {f : RealTest} (hf : IsUnitBumpAt f x s) (hr : 0 < r) :
    IsUnitBumpAt (resize f r) (r • x) (r * s) := by
  refine ⟨fun y => ?_, (Crossing.Unitarity.Word.resize_mass f hr).trans hf.mass, ?_⟩
  · rw [resize_apply f hr]
    exact mul_nonneg (by positivity) (hf.nonneg _)
  · intro y hy
    have hmem : r⁻¹ • y ∈ Function.support f := by
      intro h
      exact hy (by rw [resize_apply _ hr, h, mul_zero])
    have hd := Metric.mem_closedBall.mp (hf.support hmem)
    have he := dist_smul₀ r (r⁻¹ • y) x
    rw [smul_inv_smul₀ hr.ne', Real.norm_eq_abs, abs_of_pos hr] at he
    exact Metric.mem_closedBall.mpr (he.trans_le (mul_le_mul_of_nonneg_left hd hr.le))

private theorem ratio_pow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    ((Real.sqrt a)⁻¹) ^ (k + k) =
      (a⁻¹ * b) ^ k * ((Real.sqrt b)⁻¹) ^ (k + k) := by
  rw [← two_mul, pow_mul, pow_mul, inv_pow (Real.sqrt a) 2, inv_pow (Real.sqrt b) 2,
    Real.sq_sqrt ha.le,
    Real.sq_sqrt hb.le, ← mul_pow, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]

theorem moment_zoom (h₁ : 0 < profile P 1) (hr : 0 < r) (hp : 0 < profile P r)
    (f g : Fin k → RealTest) :
    moment (normalized P) (List.ofFn fun i => resize (f i) r) (List.ofFn fun i => resize (g i) r) =
      (↑(((profile P 1)⁻¹ * profile P r) ^ k) : ℂ) *
        moment (zoom P (profile P) r) (List.ofFn f) (List.ofFn g) := by
  rw [normalized, zoom, moment_map_smul, moment_map_smul, moment_spatial P hr]
  simp only [List.map_ofFn, List.length_ofFn, Function.comp_def, ← Complex.ofReal_pow,
    ← mul_assoc, ← Complex.ofReal_mul, ratio_pow h₁ hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Recurrence
