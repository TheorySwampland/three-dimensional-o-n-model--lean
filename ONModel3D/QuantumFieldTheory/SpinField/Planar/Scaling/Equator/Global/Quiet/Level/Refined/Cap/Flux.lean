module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! Integrate the one-sided conformal weight in the height coordinate.
The two sides of a cap have a common normalization. Their weighted
difference cancels that normalization before the cutoff is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap

open Filter Real MeasureTheory
open scoped Topology

/-- Disk flux in terms of its azimuthally integrated density. -/
def flux (r : ℝ) (f : ℝ → ℝ) :=
  (2*π / sin r) * ∫ z in cos r..1, (z - cos r) * f z

def balance (r a b : ℝ) := (1+cos r)^2 * a - (1-cos r)^2 * b

theorem uniform (r d : ℝ) :
    flux r (fun _ => d) = π * (1-cos r)^2 / sin r * d := by
  rw [flux,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem cancel (r d : ℝ) :
    balance r (flux r (fun _ => d)) (flux (π-r) (fun _ => d)) = 0 := by
  rw [balance,uniform,uniform,cos_pi_sub,sin_pi_sub]
  ring

theorem transfer {r : ℝ} {a b d : ℕ → ℝ}
    (ha : Tendsto (fun n => a n - flux r (fun _ => d n)) atTop (𝓝 0))
    (hb : Tendsto (fun n => b n - flux (π-r) (fun _ => d n)) atTop (𝓝 0)) :
    Tendsto (fun n => balance r (a n) (b n)) atTop (𝓝 0) := by
  have h := (ha.const_mul ((1+cos r)^2)).sub (hb.const_mul ((1-cos r)^2))
  rw [mul_zero,mul_zero,sub_zero] at h
  refine h.congr fun n => ?_
  rw [mul_sub,mul_sub,sub_sub_sub_comm]
  exact sub_eq_self.mpr (cancel r (d n))

theorem shift (r a b t : ℝ) :
    balance r (a+t) (b+t) = balance r a b + 4*cos r*t := by
  unfold balance
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap
end
