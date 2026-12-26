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
open Collision.Ring (factor link spinUnit)
open scoped Topology

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ r u : ℝ} {n : ℕ} {w : Site}

theorem kernel_pos_at (Γ : Ring.Gauge) (hw : Between n r w) :
    0 < Γ.kernel 0 (point n w) := by
  have hp : 0 < ‖point n w‖ := (half_pos hw.pos).trans_le hw.lower
  exact Ring.Control.kernel_pos Γ (norm_pos_iff.mp hp).symm

theorem kernel_inv_at (hc : Γ.Comparable r 16) (hw : Between n r w) :
    0 < Γ.kernel 0 (point n w) ∧ Γ.rate r / Γ.kernel 0 (point n w) ≤ 16 := by
  have hp := kernel_pos_at Γ hw
  have hl : 0 < ‖point n w‖ := (half_pos hw.pos).trans_le hw.lower
  have hd : 0 < radius (0 - point n w) :=
    radius_pos (sub_ne_zero.mpr (norm_pos_iff.mp hl).symm)
  refine ⟨hp, (div_le_iff₀ hp).mpr (hc hd ?_)⟩
  refine (Ring.radius_le_two_norm _).trans ?_
  rw [zero_sub,norm_neg]
  linarith only [hw.upper]

theorem link_bound_at (h : Ring.Control ν z Γ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ p v : Site, Inside n u p → Between n u v →
      |link ν z n p v| ≤ 256 * Γ.rate u := by
  filter_upwards [h.edge_quarter hu] with n hn p v hp hv
  have h₀ : 0 ≤ link ν z n p v :=
    mul_nonneg (sq_nonneg _) (Threshold.twoPoint_nonneg h.free _)
  rw [abs_of_nonneg h₀]
  refine (mul_le_mul_of_nonneg_left (hn p v (hv.dist_inner hp)) (sq_nonneg (spinUnit z n))).trans_eq ?_
  have hs := Ring.spinUnit_pos z n
  rw [Ring.rightUnitAt, Ring.leftUnit]
  field_simp
  ring

theorem kernel_pos (Δ : ℝ) (hw : Between n r w) :
    0 < powerKernel Δ 0 (point n w) :=
  kernel_pos_at (Ring.homogeneous Δ) hw

theorem kernel_inv (h : Regular ν z Δ) (hw : Between n r w) :
    0 < powerKernel Δ 0 (point n w) ∧ factor Δ r / powerKernel Δ 0 (point n w) ≤ 16 :=
  kernel_inv_at (h.comparable hw.pos) hw

theorem link_bound (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ p v : Site, Inside n u p → Between n u v →
      |link ν z n p v| ≤ 256 * factor Δ u :=
  link_bound_at (h.control hg) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
