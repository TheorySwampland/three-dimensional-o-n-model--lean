module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current

/-! Convert the finite-row density and the harmonic history to
the local units used in the free graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread

open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos boxSum_mono boxDensity free_at_chi axial)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Dose.Transport (magnet magnet_sq)
open Thermal.Length.Weak (level)
open Thermal.Exclusion.Wall.Response.Vector (level_eq)
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Length.Return (Active)

variable {ν : State} {α C : ℝ} {d s : ℕ}

theorem history (h : Power.Row ν α C d) (s : ℕ) (hsd : s ≤ d) :
    NonGaussian.Charge.Regular (amplitude ν) (-(3/2)) C s := by
  intro r hr hs
  have h₁ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₂ : 0 < (s:ℝ) := Nat.cast_pos.mpr (hr.trans hs)
  have ht := (one_le_div h₁).mpr (Nat.cast_le.mpr hs)
  rw [show (r:ℝ)/s = ((s:ℝ)/r)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv]
  apply (div_le_iff₀ (h.free.amplitude_pos _)).mp
  exact (h.harmonic r s hr hs hsd).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (sub_le_self _ h.pos.le)) (zero_le_one.trans h.constant))

theorem level_small {β : Length.Band} (h : Power.Row (XY.freeState β) α C d)
    (hs : 1 ≤ s) (hsd : s ≤ d) :
    Thermal.Length.Weak.level β s ^ 2 ≤ C * axial (XY.freeState β) s := by
  rw [Thermal.Length.Weak.level_sq (Length.in_band β.property)]
  exact (h.density s hs hsd).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Spread
end
