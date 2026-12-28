module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.First

/-! Convert the critical density and the harmonic history to
the local units used in the free graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread

open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos boxSum_mono boxDensity free_at_chi axial)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Thermal.Dose.Transport (magnet magnet_sq)
open Thermal.Length.Weak (level)
open Thermal.Exclusion.Wall.Response.Vector (level_eq)
open Plan.Scale

variable {ν : State} {α C : ℝ} {d s : ℕ}

theorem history (h : Growth ν α C) (s : ℕ) :
    NonGaussian.Charge.Regular (amplitude ν) (-(3/2)) C s := by
  intro r hr hs
  have h₁ : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₂ : 0 < (s:ℝ) := Nat.cast_pos.mpr (hr.trans hs)
  have ht := (one_le_div h₁).mpr (Nat.cast_le.mpr hs)
  rw [show (r:ℝ)/s = ((s:ℝ)/r)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity),
    Real.rpow_neg (by positivity), inv_inv]
  apply (div_le_iff₀ (amplitude_pos h.free _)).mp
  exact (h.harmonic r s hr hs).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (sub_le_self _ h.pos.le)) h.constant_pos.le)

theorem level_large (h : Growth ν α C) (hd : 1 ≤ d) :
    level betaChi d ≤ Real.sqrt (C * 8^3) * leg ν (8*d) := by
  have hp := h.constant_pos
  have ha := leg_pos h.free (8*d)
  have h₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  apply le_of_sq_le_sq _ (by positivity)
  rw [level_eq h.free, magnet_sq h.free hd, mul_pow, leg_sq h.free,
    Real.sq_sqrt (by positivity), boxDensity, div_le_iff₀ (by positivity)]
  refine (boxSum_mono h.free (by omega : d ≤ 8*d)).trans
    ((h.volume (by omega : 1 ≤ 8*d)).2.trans_eq ?_)
  push_cast
  ring

theorem level_small (h : Growth ν α C) (hs : 1 ≤ s) :
    level betaChi s ^ 2 ≤ C * axial ν s := by
  rw [level_eq h.free, magnet_sq h.free hs]
  exact (h.density s hs).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Spread
