module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Small first harmonic controls the odd part and the relative change of the even part. -/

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

theorem orbit_of_tau {δ : ℝ} (ht : τ g S T ≤ 1 / 8) (hd : 8 * τ g S T ≤ δ) :
    Orbit S T (graphWeight g.left g.right g.coupling) δ := by
  have hτ := Thermal.Ring.Patch.nonneg g S T
  have he (a b : V → Circle) :
      |even S T (graphWeight g.left g.right g.coupling) a b - mass g S T a b| ≤
        4 * (mass g S T a b * τ g S T ^ 2) := by
    simpa only [one_mul] using opposite g S T a b ht 1
  have hm (a b : V → Circle) : mass g S T a b ≤
      2 * even S T (graphWeight g.left g.right g.coupling) a b := by
    have hp := mass_pos g S T a b
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ ht 2) hp.le
    linarith only [(abs_le.mp (he a b)).1, hs, hp]
  refine ⟨by linarith, fun a b => ?_, fun a b u => ?_⟩
  · refine (odd g S T a b ht).trans ?_
    rw [mul_comm 2 δ, mul_assoc δ]
    exact mul_le_mul hd (hm a b) (mass_pos _ _ _ _ _).le (by linarith)
  · have hp := (mass_pos g S T a b).trans_le (hm a b)
    have hp' : 0 ≤ even S T (graphWeight g.left g.right g.coupling) a b := by linarith
    have hs := mul_le_mul_of_nonneg_right (hm a b) (sq_nonneg (τ g S T))
    have hd' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) hp'
    have hu := mul_nonneg hp' (sq_nonneg (τ g S T))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (δ ^ 2)) hp')
    linarith only [(abs_le.mp (he a b)).1, (abs_le.mp (opposite g S T a b ht u)).2, hs, hd', hu]

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
