module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Integral
public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Normalization
import Mathlib.Tactic

/-! The untwisted sum of dimensions gives the exact total mass and bounds all twisted characters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N L : ℕ+} {r : ℕ} {τ : Momentum → ℂ}

theorem dimension_sum (N : ℕ+) (hr : 0 < r) :
    HasSum (fun a : Occupation =>
      (Module.finrank ℂ (polarization N a) : ℝ) * Real.exp (-(r : ℝ) * frequency a))
      (Real.exp (Shape.d N * Shape.B r)) := by
  have h := phase_sum (τ := fun _ => 1) hr rfl (by simp) (by simp) (1 : H N)
  rw [partition_one N hr] at h
  apply Complex.hasSum_ofReal.mp
  simp only [weight, mul_one, character_one] at h
  simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, mul_comm] using h

theorem partition_bound (hr : 0 < r) (h₀ : τ 0 = 1)
    (ha : ∀ u v, τ (u + v) = τ u * τ v) (hn : ∀ u, ‖τ u‖ = 1) (g : H N) :
    ‖partition r τ g‖ ≤ Real.exp (Shape.d N * Shape.B r) := by
  refine (phase_sum hr h₀ ha hn g).norm_le_of_bounded (dimension_sum N hr) fun a => ?_
  rw [norm_mul, norm_phase hn, mul_comm]
  exact mul_le_mul_of_nonneg_right (character_le a g) (Real.exp_pos _).le

theorem translation_bound (hr : 0 < r) (y : Square L) (g : H N) :
    ‖partition r (translation y) g‖ ≤ Real.exp (Shape.d N * Shape.B r) :=
  partition_bound hr (translation_zero y) (translation_add y) (translation_norm y) g

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
