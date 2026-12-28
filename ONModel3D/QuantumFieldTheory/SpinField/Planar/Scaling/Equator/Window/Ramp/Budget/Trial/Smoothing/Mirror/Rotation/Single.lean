module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle.Even
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Tower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One end of a pair of separated boxes. Varying the absolute
angle of the table after averaging its two signs costs the second
harmonic of the box with its exterior wired. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

open MeasureTheory StatisticalMechanics PhaseDiagram
open Relay Relay.Angle

variable {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)} {C D S T : Finset Site}

private theorem compare {x y g t : ℝ} (hg : 0 < g) (ht : 0 ≤ t) (hl : t ≤ 1/64)
    (hx : |g - x| ≤ 4 * g * t) (hy : |g - y| ≤ 4 * g * t) :
    |x - y| ≤ 16 * y * t := by
  have h : g ≤ 2 * y := by
    linarith only [(abs_le.mp hy).2, mul_le_mul_of_nonneg_left hl hg.le, hg]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hx).1, (abs_le.mp hx).2,
    (abs_le.mp hy).1, (abs_le.mp hy).2, mul_le_mul_of_nonneg_right h ht]

theorem turn_bound (hβ : 0 ≤ β) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : C ⊆ D) (ht : harmonic β μ D C 1 ≤ 1/8)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) (z w : Circle) :
    |signAverage β μ D C (turn z σ) y - signAverage β μ D C (turn w σ) y| ≤
      16 * signAverage β μ D C (turn w σ) y * harmonic β μ D C 2 := by
  have hu : harmonic β μ D C 2 ≤ 1/64 :=
    (second_le hβ μ h).trans ((pow_le_pow_left₀ (harmonic_nonneg hβ μ h _) ht 2).trans
      (by norm_num))
  refine compare (ground_pos β μ D C σ y) (harmonic_nonneg hβ μ h _) hu ?_ ?_
  · rw [← Collar.ground_turn β μ D σ y z]
    exact signAverage_tail hβ μ h ht _ _
  · rw [← Collar.ground_turn β μ D σ y w]
    exact signAverage_tail hβ μ h ht _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation
end
