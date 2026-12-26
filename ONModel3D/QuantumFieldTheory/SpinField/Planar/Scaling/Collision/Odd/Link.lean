module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Link.Close
import Mathlib.Tactic.FieldSimp

/-! The origin and a moving site in a fixed annulus stay separated.
The reciprocal shell weight therefore cancels the limiting link
uniformly, even when the inner site also moves. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian QFTInfra.Foundation
open Critical.Interaction (radius)
open Harmonic.Spatial (point)
open Collision.Ring (factor factor_pos link spinUnit)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ r u γ : ℝ} {n : ℕ} {w : Site}

theorem kernel_pos (Δ : ℝ) (hw : Between n r w) :
    0 < powerKernel Δ 0 (point n w) := by
  have hp : 0 < ‖point n w‖ := (half_pos hw.pos).trans_le hw.lower
  exact factor_pos Δ (radius_pos (sub_ne_zero.mpr (norm_pos_iff.mp hp).symm))

theorem kernel_inv (h : Regular ν z Δ) (hw : Between n r w) :
    0 < powerKernel Δ 0 (point n w) ∧ factor Δ r / powerKernel Δ 0 (point n w) ≤ 16 := by
  have hp := kernel_pos Δ hw
  have hl : 0 < ‖point n w‖ := (half_pos hw.pos).trans_le hw.lower
  have hd : 0 < radius (0 - point n w) :=
    radius_pos (sub_ne_zero.mpr (norm_pos_iff.mp hl).symm)
  have hu := Ring.radius_le_two_norm (0 - point n w)
  rw [zero_sub, norm_neg] at hu
  refine ⟨hp, (div_le_iff₀ hp).mpr ?_⟩
  refine (Ring.factor_antitone (by linarith only [h.lower] : 0 < Δ)
    (div_pos hd (by norm_num : (0:ℝ) < 4)) ?_).trans (Ring.factor_quarter h hd)
  rw [zero_sub]
  linarith only [hu, hw.upper]

theorem link_bound (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ p v : Site, Inside n u p → Between n u v →
      |link ν z n p v| ≤ 256 * factor Δ u := by
  filter_upwards [Ring.edge_quarter h hg hu] with n hn p v hp hv
  have h₀ : 0 ≤ link ν z n p v :=
    mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg h.free _)
  rw [abs_of_nonneg h₀]
  refine (mul_le_mul_of_nonneg_left (hn p v (hv.dist_inner hp)) (sq_nonneg (spinUnit z n))).trans_eq ?_
  have hs := Ring.spinUnit_pos z n
  rw [Ring.rightUnit, Ring.leftUnit]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
