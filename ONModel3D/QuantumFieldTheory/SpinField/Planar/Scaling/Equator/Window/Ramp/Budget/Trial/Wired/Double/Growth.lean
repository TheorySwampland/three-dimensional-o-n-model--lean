module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First
import Mathlib.Tactic.Linarith

/-! Conversion of the actual charge history to the exponent used by
the reflected shell estimate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open NonGaussian NonGaussian.Bridge
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Length Thermal.Length.Weak
open Plan.Scale

variable {ν : State} {α C : ℝ} {s d : ℕ}

theorem ratio_sq (h : Growth ν α C) (hs : 1 ≤ s) (hd : s ≤ d) :
    amplitude ν s / amplitude ν d ≤ C * ((d:ℝ) / s) ^ 2 := by
  have hp := h.pos
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hx : (1:ℝ) ≤ d / (s:ℝ) := (one_le_div hs').mpr (Nat.cast_le.mpr hd)
  have he : ((d:ℝ) / s) ^ ((3:ℝ)/2 - α) ≤ ((d:ℝ) / s) ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  exact (h.harmonic s d hs hd).trans (mul_le_mul_of_nonneg_left he h.constant_pos.le)

theorem regular (h : Growth ν α C) (d : ℕ) :
    Charge.Regular (amplitude ν) (-2) C d := by
  intro s hs hd
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (hs.trans hd)
  rw [Real.rpow_neg (by positivity),Real.rpow_two,← inv_pow,inv_div]
  exact (div_le_iff₀ (amplitude_pos h.free d)).mp (ratio_sq h hs hd)

theorem comparable (h : Growth ν α C) (hs : 1 ≤ s) (hd : s ≤ d)
    {A : ℝ} (ha : (d:ℝ) / s ≤ A) : amplitude ν s ≤ C * A^2 * amplitude ν d := by
  apply (div_le_iff₀ (amplitude_pos h.free d)).mp
  exact (ratio_sq h hs hd).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) ha _) h.constant_pos.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
