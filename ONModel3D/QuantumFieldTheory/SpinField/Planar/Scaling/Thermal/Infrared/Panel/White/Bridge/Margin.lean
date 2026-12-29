module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Margin.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Avoidance
import Mathlib.Tactic.Linarith

/-! Every realisation of the public grid clears the two panels.
The radial gap also pays for separation of their inner boxes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window.Ramp Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Bridge (in_cube in_ball)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {D J : Finset Site} {c : Site} (g : Gap c R D)

theorem clear (hw : 1 / g.width ≤ N^t.β) (ω : t.Ω (t.U g J)) :
    Bridge.Clear t.r g.P g.Q (t.A (t.U g J) ω) := by
  have hr : (1:ℝ) ≤ t.r := Nat.one_le_cast.mpr t.size.positive
  have hs : (t.r:ℝ) ≤ N^(-(4*t.β)) * R := by
    rw [t.size.exact_radius,mul_left_comm]
    apply le_mul_of_one_le_right (Nat.cast_nonneg _)
    have he : N^(-(4*t.β)) * N = N^(-(4*t.β) + 1) := by
      rw [Real.rpow_add t.size.base,Real.rpow_one]
    rw [he]
    exact Real.one_le_rpow t.size.one (by linarith [t.size.small])
  constructor
  · intro x hx y hy z hz
    have hz' := t.chosen g hw ω hz
    have h₁ := t.distance g z hz' x (mem_union_right _ hx)
    have h₂ := t.distance_outer g hw z hz' y hy
    rw [← dist_eq_norm] at h₁ h₂
    exact ⟨fun h => by linarith only [h₁,hs,hr,in_cube.mp h],
      fun h => by linarith only [h₂,hs,hr,in_cube.mp h]⟩
  intro x hx y hy
  have h₁ := (in_ball (zero_le_one.trans g.one)).mp (g.inside hx)
  have h₂ := lt_of_not_ge (mt (in_ball (zero_le_one.trans (g.one.trans g.lt.le))).mpr
    (disjoint_left.mp g.outside hy))
  have he := dist_triangle y x c
  rw [dist_comm y x] at he
  have hw' := t.size.width g.width_pos hw
  unfold Gap.width at hw'
  linarith only [h₁,h₂,he,hw',t.size.clearance.2.2.2,hr,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
