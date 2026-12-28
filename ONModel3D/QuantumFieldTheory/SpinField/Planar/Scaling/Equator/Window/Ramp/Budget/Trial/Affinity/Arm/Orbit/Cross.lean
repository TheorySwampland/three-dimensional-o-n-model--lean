module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit.Generic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Mode
import Mathlib.Tactic.Linarith

/-! Control both orders of pinning through a single transverse estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge.Twist
open MeasureTheory
open Thermal.Ring (identify harmonic_le_pow)
open Thermal.Ring.Patch (root τ)
open Thermal.Length.Wire

namespace Rotation

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (g : NonGaussian.Bridge.Graph V E) (S T : Finset V)
open Stress.Fixed.Construction.WallGate

theorem first_le {d : ℝ} (hd : Disjoint S T) (hsmall : d ≤ 1 / 32)
    (hc : ∀ t : ℝ, 0 < t →
      Angle.cross g.left g.right g.coupling (Angle.pinField S t) (Angle.pinField T t) ≤ d) :
    τ g S T ≤ 4 * d := by
  obtain ⟨K, hk, hp, _⟩ := Hole.pin_profile g.nonneg hd hc
  have hw : graphWeight g.left g.right g.coupling =
      XY.angleWeight g.charge g.coupling 1 := graphWeight_eq _ _ _
  rw [hw] at hp
  have hp' : Hole.Profile (Pole.law g S T) K := hp
  have hm : Pole.law g S T quarter ≤ ∫ z, Pole.law g S T z ∂XY.uniform := by
    have ht := (Tube.orthogonal_ratio (x := g.left) (y := g.right) hd g.nonneg).trans
      (Tube.marginal_product_le (x := g.left) (y := g.right) hd g.nonneg)
    have hz := total_pos (continuous_graphWeight g.left g.right g.coupling) (graphWeight_pos _ _ _)
    have hu := (div_le_div_iff_of_pos_right hz).mp ht
    rw [wired_mean, hw] at hu
    exact hu
  have he := excess_bound g S T fun z => hp'.mono (Hole.re_interval z).2
  have hpos := (hp'.positive quarter).trans_le hm
  have hK := hp'.nonneg
  have ha : Real.exp (2 * K) ≤ 1 + 4 * d := by
    have hb : |2 * K| = 2 * K := abs_of_nonneg (by linarith)
    have he' := Real.abs_exp_sub_one_le (show |2 * K| ≤ 1 by linarith)
    linarith only [(abs_le.mp he').2, hb, hk]
  apply le_of_mul_le_mul_right _ hpos
  have hu := hp'.parallel.trans (mul_le_mul ha hm (hp'.positive _).le (by linarith))
  linarith only [he, hu]

theorem both {d : ℝ} (hd : Disjoint S T) (hsmall : d ≤ 1 / 32)
    (hc : ∀ t : ℝ, 0 < t →
      Angle.cross g.left g.right g.coupling (Angle.pinField S t) (Angle.pinField T t) ≤ d) :
    Orbit S T (graphWeight g.left g.right g.coupling) (32 * d) ∧
      Orbit T S (graphWeight g.left g.right g.coupling) (32 * d) := by
  have h := first_le g S T hd hsmall hc
  have h' : τ g T S ≤ 4 * d := by
    rw [← Wired.mode_one, Wired.mode_swap g hd.symm, Wired.mode_one]
    exact h
  exact ⟨orbit_of_tau g S T (by linarith) (by linarith),
    orbit_of_tau g T S (by linarith) (by linarith)⟩

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
