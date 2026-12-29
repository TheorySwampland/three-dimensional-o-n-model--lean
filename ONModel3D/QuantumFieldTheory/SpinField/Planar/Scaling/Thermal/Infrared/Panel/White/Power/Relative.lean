module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Tail
import Mathlib.Tactic.Linarith

/-! Relative error and one-leg signal on a single interval of a
capped row. All four radii in the comparison stay within the cap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Resolution

open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian.Threshold NonGaussian.Qualification
variable {ν : State} {α C N h x y : ℝ} {r R : ℕ}
    (t : Resolution ν α C N h r R)
include t

theorem short (hx : 0 ≤ x) (hxy : x ≤ y) (hs : y ≤ x + sigma α h) (hy : y ≤ 1) :
    2*(D ν r N y-D ν r N x) - (Q ν r N y-Q ν r N x) ≤ 3*sigma α h := by
  have b := t.increment hx hxy hy
  linarith only [b.harmonic,b.magnetic,hs,t.reserve,
    mul_nonneg t.growth.pos.le (sub_nonneg.mpr hxy)]

theorem leg_bound (hx : 0 ≤ x) (hx' : x+h ≤ 1) :
    axial ν (trialRadius r N α h x) / axial ν (radius r N x) / omega α h N ^ 2 ≤
      N^(-sigma α h / 4) := by
  have hu : x + sigma α h ≤ 1 := by linarith only [hx',t.narrow,t.reserve]
  rw [trialRadius,← Row.magnetic_power t.growth.free t.large,omega,
    ← Real.rpow_mul_natCast t.pos.le,← Real.rpow_sub t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  push_cast
  linarith only [(t.increment hx (le_add_of_nonneg_right t.reserve.le) hu).magnetic,
    t.reserve, mul_pos t.growth.pos t.reserve]

theorem relative_cost (hx : 0 ≤ x) (hx' : x+h ≤ 1) :
    Trial.Relay.cost ν (trialRadius r N α h x) (wallRadius r N α h x) /
      keep α h (Q ν r N) (D ν r N) N x ≤ N^(-(epsilon α*h)/2) := by
  have hl : x + sigma α h ≤ 1 := by linarith only [hx',t.narrow,t.reserve]
  have hu : 0 ≤ x + h - sigma α h := by linarith only [hx,t.narrow,t.reserve]
  have h₁ := t.short hx (le_add_of_nonneg_right t.reserve.le) le_rfl hl
  have h₂ := t.short hu (sub_le_self _ t.reserve.le) (by linarith only) hx'
  rw [Trial.Relay.cost, trialRadius,wallRadius,
    ← Row.harmonic_power t.growth.free t.large,← Row.magnetic_power t.growth.free t.large,
    ← Real.rpow_mul_natCast t.pos.le,← Real.rpow_add t.pos,keep,← Real.rpow_sub t.pos]
  apply Real.rpow_le_rpow_of_exponent_le t.large.le
  unfold Plan.Scale.k
  push_cast
  linarith only [h₁,h₂,sigma_eq α h,t.reserve]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Resolution
