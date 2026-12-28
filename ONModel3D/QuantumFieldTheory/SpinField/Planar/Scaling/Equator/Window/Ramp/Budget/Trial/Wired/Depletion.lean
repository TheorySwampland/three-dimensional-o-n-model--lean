module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single remote root admits a weak replacement after arbitrary
depletion off the fourfold cube. In particular the bound is uniform
in the radii left over by a previously read path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Chain.Signed (environment)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Thermal.Length.Weak (left sample)
open Thermal.Exclusion.Wall.Response.Vector (outside)
open Plan.Scale (State leg)

open Thermal.Exclusion.Wall.Response.Vector (level_eq)
open Thermal.Length.Weak (weight_eq)
open Thermal.Dose.Transport (magnet)
open NonGaussian.Bridge (response_nonneg)
open Plan.Scale (Growth leg_pos)

variable {ν : State} {α C : ℝ}

theorem relative_arm (a : Growth ν α C) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ RelativeArm ν K := by
  obtain ⟨H,hH,h⟩ := Depletion.outer ht
  have hC := a.constant_pos
  refine ⟨Real.sqrt C*H,by positivity,?_⟩
  intro s d hs hd
  filter_upwards [h s d hs hd] with N hN
  intro q hq hu hv g
  have he := hN q ⟨hq,hu,hv⟩
  dsimp only at he
  rw [weight_eq ⟨betaChi_pos,le_rfl⟩ hs,level_eq a.free] at he
  have hp : leg ν s ≤ Real.sqrt C * magnet ν s := by
    rw [magnet,← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt (a.density s hs).1
  have hl := leg_pos a.free s
  have hn : 0 ≤ fixed g none ((left s N).image some) := Thermal.Length.Weak.fixed_nonneg ..
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) hn).trans ?_
  rw [mul_left_comm ((s:ℝ)^3),mul_left_comm (fixed g _ _),mul_assoc (Real.sqrt C)]
  exact mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg C)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
