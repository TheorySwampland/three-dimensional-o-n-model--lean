module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Opposite rotations cancel the first harmonic at every pair of pin tables. -/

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
  (a b : V → Circle)

theorem remainder (ht : τ g S T ≤ 1 / 8) (u : Circle) :
    |profile g S T a b u - mass g S T a b -
      2 * (Pole.mode (profile g S T a b) 1 * (u : ℂ)).re| ≤
      4 * (mass g S T a b * τ g S T ^ 2) := by
  apply Relay.Angle.series (continuous_profile g S T a b) (mode_zero g S T a b)
  intro n
  refine (mode_le g S T a b (n + 2)).trans ?_
  rw [add_comm, pow_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Thermal.Ring.Patch.nonneg g S T) ht n)
    (mul_nonneg (mass_pos _ _ _ _ _).le (sq_nonneg _))

theorem opposite (ht : τ g S T ≤ 1 / 8) (u : Circle) :
    |even S T (graphWeight g.left g.right g.coupling) a (fun i => u * b i) -
      mass g S T a b| ≤ 4 * (mass g S T a b * τ g S T ^ 2) := by
  have h₁ := abs_le.mp (remainder g S T a b ht u)
  have h₂ := abs_le.mp (remainder g S T a b ht (-u))
  rw [Circle.coe_neg, mul_neg, Complex.neg_re] at h₂
  have he : (fun i => -(u * b i)) = fun i => (-u) * b i := by
    funext i
    apply Circle.ext
    simp
  rw [even, he]
  change |(profile g S T a b u + profile g S T a b (-u)) / 2 - _| ≤ _
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.1], by linarith only [h₁.2, h₂.2]⟩

theorem odd (ht : τ g S T ≤ 1 / 8) :
    |joint S T (graphWeight g.left g.right g.coupling) a b -
      joint S T (graphWeight g.left g.right g.coupling) a (fun i => -(b i))| ≤
      8 * τ g S T * mass g S T a b := by
  have h₁ := abs_le.mp (remainder g S T a b ht 1)
  have h₂ := abs_le.mp (remainder g S T a b ht (-1))
  have he : (fun i => (-1 : Circle) * b i) = fun i => -(b i) := by
    funext i
    apply Circle.ext
    simp
  rw [Circle.coe_neg, Circle.coe_one, mul_neg, mul_one, Complex.neg_re] at h₂
  rw [Circle.coe_one, mul_one] at h₁
  have h₃ := abs_le.mp ((Complex.abs_re_le_norm _).trans (mode_le g S T a b 1))
  rw [pow_one] at h₃
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (Thermal.Ring.Patch.nonneg g S T)) (mass_pos g S T a b).le
  have h₅ := mul_nonneg (mass_pos g S T a b).le (Thermal.Ring.Patch.nonneg g S T)
  have hp : profile g S T a b 1 = joint S T (graphWeight g.left g.right g.coupling) a b :=
    by simp [profile]
  rw [← hp, ← he]
  change |profile g S T a b 1 - profile g S T a b (-1)| ≤ _
  apply abs_le.mpr
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄, h₅]

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
