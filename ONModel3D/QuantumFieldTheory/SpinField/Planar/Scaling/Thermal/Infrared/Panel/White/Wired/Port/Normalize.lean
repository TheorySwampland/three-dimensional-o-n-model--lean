module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Port.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same-temperature axial leg is bounded by the level of its own
box. The point estimate holds beyond the mass window as well. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open NonGaussian.Threshold (axial boxDensity)
open Thermal.Length.Weak (weight_eq)
open Current.Twist.Row.Jump (tile_size)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {s : ℕ} {b R K : ℝ}

theorem normalize (β : Length.Band) (hs : 1 ≤ s) (hb : 0 ≤ b)
    (he : b * Thermal.Length.Wire.weight β s ≤ K * R) :
    b ≤ (343 * Real.sqrt pointDecayConstant * K) / leg (XY.freeState β) s *
      (R / (box (3*s)).card) := by
  have hc := pointDecayConstant_pos
  have hx := Thermal.Length.Return.Active.band β
  have hl : 0 < leg (XY.freeState β) s := Real.sqrt_pos.mpr (hx.axial_pos s)
  have hp : leg (XY.freeState β) s ≤ Real.sqrt pointDecayConstant * Thermal.Length.Weak.level β s := by
    rw [leg,Thermal.Length.Weak.level,← Real.sqrt_mul hc.le]
    exact Real.sqrt_le_sqrt (Record.Axis.regular_upper hx.regular hs)
  rw [weight_eq (Thermal.Length.in_band β.property) hs] at he
  have hn : 0 < ((box (3*s)).card:ℝ) :=
    (pow_pos (Nat.cast_pos.mpr hs) 3).trans_le (tile_size hs).1
  rw [div_mul_div_comm,le_div_iff₀ (mul_pos hl hn)]
  calc
    _ ≤ b * ((Real.sqrt pointDecayConstant * Thermal.Length.Weak.level β s) * (343 * (s:ℝ)^3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp (tile_size hs).2 hn.le (hl.le.trans hp)) hb
    _ = 343 * Real.sqrt pointDecayConstant * (b * ((s:ℝ)^3 * Thermal.Length.Weak.level β s)) := by ring
    _ ≤ 343 * Real.sqrt pointDecayConstant * (K * R) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Wired.Port
end
