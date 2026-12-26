module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup

/-! The ordinary two-point reading lies strictly below the cap at a
lower distance bound. An upper distance bound controls the cap in
the reverse direction, with a common ratio for the annulus. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Quad (d)
open Gram (physical g)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {x u : Point 2} {s t r H : ℝ}

theorem green_pos (Δ : ℝ) (hr : 0 < r) : 0 < green Δ r :=
  Real.rpow_pos_of_pos hr _

theorem green_anti (hΔ : 0 < Δ) (hs : 0 < s) (hst : s ≤ t) : green Δ t ≤ green Δ s :=
  Real.rpow_le_rpow_of_nonpos hs hst (by linarith)

theorem power_le (hΔ : 0 < Δ) (hr : 0 < r) (hu : r ≤ d x u) :
    powerKernel Δ x u ≤ green Δ r :=
  green_anti hΔ hr hu

theorem g_eq (h : Quad.Data ν S z μ Δ α) (hx : x ≠ u) :
    g (physical ν z) x u = powerKernel Δ x u :=
  Cloud.joint_pair h.toInput h.grid h.unit hx

theorem g_le (h : Quad.Data ν S z μ Δ α) (hr : 0 < r) (hu : r ≤ d x u) :
    g (physical ν z) x u < cap Δ r := by
  have hx : x ≠ u := by
    rintro rfl
    exact hr.not_ge (hu.trans_eq (Quad.d_self x))
  rw [g_eq h hx,cap]
  exact (power_le (by linarith only [h.lower]) hr hu).trans_lt (by linarith [green_pos Δ hr])

theorem g_lower (h : Quad.Data ν S z μ Δ α) (hr : 0 < r) (hH : 1 ≤ H)
    (hx : x ≠ u) (hu : d x u ≤ H*r) :
    cap Δ r < ratio Δ H * g (physical ν z) x u := by
  have hp : 0 < H := zero_lt_one.trans_le hH
  have hq : 0 < ratio Δ H := by unfold ratio; positivity
  have he : ratio Δ H * green Δ (H*r) = 4 * green Δ r := by
    rw [ratio,green,green,Real.mul_rpow hp.le hr.le,← mul_assoc, mul_assoc 4,
      ← Real.rpow_add hp,neg_mul,add_neg_cancel,Real.rpow_zero,mul_one]
  rw [g_eq h hx]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left
    (green_anti (by linarith only [h.lower]) (Quad.d_pos hx) hu) hq.le)
  rw [he,cap]
  linarith only [green_pos Δ hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
