module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ordinary two-point power and the positive kernel in microcell units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price

open Finset StatisticalMechanics PhaseDiagram NonGaussian NonGaussian.Threshold NonGaussian.Qualification
open Equator.Window.Ramp.Budget.Plan.Scale
open PhaseDiagram.Decay.Radial (rad rad_neg mem_box_iff)
open scoped BigOperators

def kernel (X ρ : ℝ) (p q : Site) : ℝ := (X / (1 + (rad (q-p) : ℝ))) ^ ρ

theorem kernel_nonneg {X : ℝ} (hX : 0 ≤ X) (ρ : ℝ) (p q : Site) :
    0 ≤ kernel X ρ p q := Real.rpow_nonneg (by positivity) _

theorem kernel_symm (X ρ : ℝ) (p q : Site) : kernel X ρ p q = kernel X ρ q p := by
  unfold kernel
  rw [show q-p = -(p-q) by abel, rad_neg]

theorem kernel_gap (X ρ : ℝ) (p q : Site) :
    kernel X ρ p q = (X / (1 + (Equator.Window.Prediction.gap p q : ℝ))) ^ ρ := by
  have hr (z : Site) : rad z = NonGaussian.Charge.Tail.radius z :=
    le_antisymm (mem_box_iff.mp (NonGaussian.Charge.Tail.radius_le.mp le_rfl))
      (NonGaussian.Charge.Tail.radius_le.mpr (mem_box_iff.mpr le_rfl))
  simp only [kernel, Equator.Window.Prediction.gap, hr]

variable {ν : State} {α C : ℝ} {R : ℕ}

theorem axial_upper (a : Power.Row ν α C R) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ R) :
    axial ν i / axial ν j ≤ C ^ 2 * ((j : ℝ) / i) ^ (3/2 - 2*α) := by
  let V : ℝ := (j : ℝ) / i
  let g := axial ν i / axial ν j
  let b := amplitude ν i / amplitude ν j
  have hV : 0 < V := div_pos (Nat.cast_pos.mpr (hi.trans hij)) (Nat.cast_pos.mpr hi)
  have hg : 0 < g := div_pos (a.free.axial_pos _) (a.free.axial_pos _)
  have hl := a.gain i j hi hij hj
  rw [relative_ratio] at hl
  change V ^ α ≤ C * (b / g) at hl
  have hh := a.harmonic i j hi hij hj
  change b ≤ C * V ^ (3/2 - α) at hh
  change g ≤ C ^ 2 * V ^ (3/2 - 2*α)
  calc
    _ ≤ C * b / V ^ α := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hV _), mul_comm g, ← le_div_iff₀ hg, mul_div_assoc]
      exact hl
    _ ≤ (C * (C * V ^ (3/2 - α))) / V ^ α :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh a.constant_pos.le)
        (Real.rpow_nonneg hV.le _)
    _ = _ := by
      rw [← mul_assoc, mul_div_assoc, ← Real.rpow_sub hV, ← pow_two]
      congr 2
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price
end
