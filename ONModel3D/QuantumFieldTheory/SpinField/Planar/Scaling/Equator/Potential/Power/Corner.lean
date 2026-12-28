module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! The correction at a polygon corner uses the first radial moment.
An inverse square bound for a single corner controls the shift of
its outer endpoint uniformly in the number of edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

/-- First radial moment at an individual turning angle. -/
def firstMoment (K : ℝ → ℝ → ℝ) (a z : ℝ) :=
  ∫ l in (0 : ℝ)..Real.exp z, l * K a l

/-- Total correction over a regular 2n-gon when u is π/n. -/
def correction (K : ℝ → ℝ → ℝ) (u z : ℝ) :=
  (2 * Real.pi / u) * (∫ a in (0 : ℝ)..u, firstMoment K a z)

/-- A uniform bound on the corner kernel at a positive distance,
with the integrals required for the variation formulas. -/
structure Corner (K : ℝ → ℝ → ℝ) (B D : ℝ) : Prop where
  nonneg : 0 ≤ D
  bound : ∀ a ∈ Ioc 0 B, ∀ l > 0, l ^ 2 * |K a l| ≤ D
  radial : ∀ a ∈ Ioc 0 B, ∀ z, IntervalIntegrable (fun l => l * K a l) volume 0 (Real.exp z)
  angle : ∀ u ∈ Ioc 0 B, ∀ z, IntervalIntegrable (fun a => firstMoment K a z) volume 0 u

variable {K : ℝ → ℝ → ℝ} {B D u a z w : ℝ}

private theorem upper (h : Corner K B D) (ha : a ∈ Ioc 0 B) (hle : w ≤ z) :
    |firstMoment K a z - firstMoment K a w| ≤ D * (z - w) := by
  have hp := Real.exp_pos w
  have hq := Real.exp_pos z
  have hi := intervalIntegrable_inv_iff.mpr (.inr (notMem_uIcc_of_lt hp hq))
  rw [firstMoment, firstMoment, intervalIntegral.integral_interval_sub_left
    (h.radial _ ha z) (h.radial _ ha w), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (Real.exp_le_exp.mpr hle) ?_ (hi.const_mul D)).trans ?_
  · refine .of_forall fun l hl => ?_
    have hl' := hp.trans hl.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl', ← div_eq_mul_inv, le_div_iff₀ hl']
    rw [show l * |K a l| * l = l ^ 2 * |K a l| by ring]
    exact h.bound _ ha l hl'
  · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hp hq,
      Real.log_div hq.ne' hp.ne', Real.log_exp, Real.log_exp]

theorem Corner.moment (h : Corner K B D) (ha : a ∈ Ioc 0 B) (z w : ℝ) :
    |firstMoment K a z - firstMoment K a w| ≤ D * |z - w| := by
  rcases le_total w z with hw | hz
  · rw [abs_of_nonneg (sub_nonneg.mpr hw)]
    exact upper h ha hw
  · rw [abs_sub_comm, abs_sub_comm z w, abs_of_nonneg (sub_nonneg.mpr hz)]
    exact upper h ha hz

/-- The factor 2n is exactly cancelled by the length of the angle
interval. No common truncation at a positive radius is imposed. -/
theorem Corner.shift (h : Corner K B D) (hu : u ∈ Ioc 0 B) (z w : ℝ) :
    |correction K u z - correction K u w| ≤ 2 * Real.pi * D * |z - w| := by
  have hp := div_pos Real.two_pi_pos hu.1
  have hh : |∫ a in (0 : ℝ)..u, firstMoment K a z - firstMoment K a w| ≤ D * |z - w| * u := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u)
      (C := D * |z - w|) (f := fun a => firstMoment K a z - firstMoment K a w) (by
        intro a ha
        rw [uIoc_of_le hu.1.le] at ha
        rw [Real.norm_eq_abs]
        exact h.moment ⟨ha.1, ha.2.trans hu.2⟩ z w)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hu.1] using hi
  rw [correction, correction, ← mul_sub, ← intervalIntegral.integral_sub
    (h.angle _ hu z) (h.angle _ hu w), abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hh hp.le).trans_eq ?_
  rw [mul_left_comm, div_mul_cancel₀ _ hu.1.ne']
  ring

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
