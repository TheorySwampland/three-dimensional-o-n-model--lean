module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair.Basic
import Mathlib.Tactic.Linarith

/-! # The bounded-ratio part of the second harmonic estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair

open MeasureTheory Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos axial axial_pos)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Bridge (freeGraph response)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot root fixed)
open Thermal.Length.Weak (left mem_left sample)
open Thermal.Length.Arrival (four)
open Thermal.Exclusion.Wall.Response.Vector (outside outside_iff)
open Plan.Scale

variable {ν : State} {α C : ℝ} {s d a : ℕ}

theorem dilation (h : Growth ν α C) (hs : 1 ≤ s) (hsd : s ≤ d) (hd : d ≤ a * s) :
    amplitude ν s ≤ C * (a:ℝ) ^ 2 * amplitude ν d := by
  have ha := amplitude_pos h.free d
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h₁ : 1 ≤ (d:ℝ) / s := (one_le_div hs').mpr (Nat.cast_le.mpr hsd)
  have h₂ : (d:ℝ) / s ≤ a := (div_le_iff₀ hs').mpr (by exact_mod_cast hd)
  apply (div_le_iff₀ ha).mp
  apply (h.harmonic s d hs hsd).trans
  refine mul_le_mul_of_nonneg_left ?_ h.constant_pos.le
  have hu := Real.rpow_le_rpow_of_exponent_le h₁
    (show (3:ℝ)/2-α ≤ (2:ℕ) by push_cast; linarith [h.pos])
  rw [Real.rpow_natCast] at hu
  exact hu.trans (pow_le_pow_left₀ (zero_le_one.trans h₁) h₂ _)

theorem short (h : Growth ν α C) (hs : 1 ≤ s) (hsd : s ≤ d) (hd : d ≤ a * s)
    (N : ℕ) : mass s d N * amplitude ν s ≤ C * (a:ℝ) ^ 2 * amplitude ν d :=
  (mul_le_of_le_one_left (amplitude_pos h.free s).le (upper hsd N)).trans
    (dilation h hs hsd hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Pair
end
