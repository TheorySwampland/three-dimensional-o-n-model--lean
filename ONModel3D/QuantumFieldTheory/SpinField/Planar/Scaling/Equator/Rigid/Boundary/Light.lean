module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Slide
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Local integrability through the light cone. At least one null
coordinate has magnitude at least the spatial radius. Keep the other
coordinate as a translated one-dimensional singularity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open MeasureTheory Filter Set QFTInfra.Foundation
open Projection.Inversion (plane interval)
open UniqueCFT.Diamond (minkowski)

variable {Δ : ℝ}

theorem square (x : Point 2) :
    minkowski x x = (x 0 + radial (tail x)) * (x 0 + -radial (tail x)) := by
  rw [interval, sq_abs]
  change x 0 ^ 2 - radial (tail x) ^ 2 = _
  ring

theorem away : ∀ᵐ x : Point 2, minkowski x x ≠ 0 := by
  filter_upwards [time_ne radial_continuous, time_ne radial_continuous.neg] with x h₁ h₂
  rw [square, ← sub_eq_add_neg]
  exact mul_ne_zero (mt eq_neg_of_add_eq_zero_left h₂) (sub_ne_zero.mpr h₁)

def singular (Δ : ℝ) (x : Point 2) := |minkowski x x| ^ (-Δ)

private theorem majorize (hΔ : 0 ≤ Δ) (x : Point 2) (hp : tail x ≠ 0) :
    singular Δ x ≤ |x 0 + radial (tail x)| ^ (-Δ) * ‖tail x‖ ^ (-Δ) +
      |x 0 + -radial (tail x)| ^ (-Δ) * ‖tail x‖ ^ (-Δ) := by
  rw [singular, square, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rcases le_total 0 (x 0) with ht | ht
  · have he : ‖tail x‖ ≤ |x 0 + radial (tail x)| :=
      (radial_le _).trans ((le_add_of_nonneg_left ht).trans (le_abs_self _))
    rw [mul_comm]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hp) he (neg_nonpos.mpr hΔ)) (by positivity))
  · have he : ‖tail x‖ ≤ |x 0 + -radial (tail x)| :=
      (radial_le _).trans ((by linarith only [ht] : radial (tail x) ≤
        -(x 0 + -radial (tail x))).trans (neg_le_abs _))
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hp) he (neg_nonpos.mpr hΔ)) (by positivity))
      (by positivity)

theorem locallyIntegrable (hΔ : 0 ≤ Δ) (hd : Δ < 1) :
    LocallyIntegrable (singular Δ) volume := by
  refine ((shifted_power hd radial_continuous).add
    (shifted_power hd radial_continuous.neg)).mono ?_ ?_
  · have hc := radial_continuous.comp tail_continuous
    have hv : Continuous (fun x => minkowski x x) := by
      simp only [square]
      exact ((continuous_apply _).add hc).mul ((continuous_apply _).add hc.neg)
    exact (hv.measurable.abs.pow measurable_const).aestronglyMeasurable
  filter_upwards [tail_nonzero] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ singular Δ x by unfold singular; positivity),
    Real.norm_eq_abs]
  exact (majorize hΔ x hx).trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
end
