module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Radial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Measure
import Mathlib.Tactic.Ring

/-! A common logarithmic derivative cancels in the normalized heated
profile and makes that profile stationary along the dilation orbit. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical
open Equator.Rigid (line)

theorem log_scaling {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ} {b : ℝ → ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S)
    (hd : ∀ r > (0:ℝ), HasDerivAt (fun t => line Q (r * Real.exp t)) (b r) 0)
    (hratio : ∀ r > (0:ℝ), line Q 1 * b r = line Q r * b 1) :
    1/2 < axisDimension Q ∧ axisDimension Q < 3/4 ∧
      ∀ r > (0:ℝ), profile Q r = r ^ (-2*axisDimension Q) := by
  have hstrict := (hg.orbit hη hc hC hS hQ).strict
  have hp := (Axis.strict hstrict).positive
  let d := b 1 / line Q 1
  have hb (r : ℝ) (hr : 0 < r) : b r = d * line Q r := by
    dsimp only [d]
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff (hp 1 one_pos).ne').mpr (by simpa only [mul_comm] using hratio r hr)
  have htime (r : ℝ) (hr : 0 < r) (t : ℝ) :
      HasDerivAt (fun s => line Q (r * Real.exp s)) (d * line Q (r * Real.exp t)) t := by
    have hrt : 0 < r * Real.exp t := mul_pos hr (Real.exp_pos t)
    have h := (hd _ hrt).comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
    simpa only [hb _ hrt, Function.comp_def, mul_one, mul_assoc, ← Real.exp_add, add_sub_cancel]
      using h
  refine stationary hS hg hη hc hC hQ fun r hr t => ?_
  obtain ⟨_, _, _, hw⟩ := hQ
  have he (s : ℝ) : profile (action s Q) r = line Q (r * Real.exp s) / line Q (1 * Real.exp s) := by
    rw [action, flow, hw.profile_zoom hS hg hη hc (Real.exp_pos _)
      (hstrict.positive _ (Real.exp_pos _)) hr, component Q (mul_pos hr (Real.exp_pos _)),
      component Q (Real.exp_pos _), mul_div_mul_left _ _ two_ne_zero, one_mul]
  simp_rw [he]
  convert (htime r hr t).div (htime 1 one_pos t) (hp _ (mul_pos one_pos (Real.exp_pos t))).ne' using 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
