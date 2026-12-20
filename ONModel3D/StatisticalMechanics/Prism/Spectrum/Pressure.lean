module

public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Cyclic
public import ONModel3D.StatisticalMechanics.Prism.Spectrum.Secant
public import ONModel3D.StatisticalMechanics.Prism.Cross
import Mathlib.Tactic.Ring

/-! Symmetric integer secants of the pressure in prism/sampling.md,
lines 18–30 and 102–112. The linear logarithm of the transfer scale
cancels between the two endpoints and the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer

open MeasureTheory

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X] [T2Space X]
variable (A : Transfer X) {L r : ℕ}

def secant (L r : ℕ) : ℝ :=
  (A.pressure (2*L+2*r) + A.pressure (2*L-2*r) - 2 * A.pressure (2*L)) / (2 * (r : ℝ))

theorem secant_eq_cross (hrL : r < L) :
    A.secant L r = cross A.pressure (2*L-2*r) (2*r) / (2 * (r : ℝ)) := by
  rw [secant, cross, show 2*L-2*r+2*(2*r) = 2*L+2*r by omega,
    show 2*L-2*r+2*r = 2*L by omega, add_comm (A.pressure (2*L+2*r))]

theorem secant_nonneg (hr : 0 < r) (hrL : r < L) : 0 ≤ A.secant L r := by
  rw [A.secant_eq_cross hrL]
  exact div_nonneg (cross_nonneg A.monotone_slope _ _)
    (mul_pos zero_lt_two (Nat.cast_pos.mpr hr)).le

theorem spectral_bound (hr : 0 < r) (hrL : r < L) {x : ℝ} (hx : |x| ≤ r) :
    Real.sqrt (∫ y, y.val ^ ((2 : ℝ)*L + 2*x) ∂A.spectral.toMeasure) *
      Real.sqrt (∫ y, y.val ^ ((2 : ℝ)*L - 2*x) ∂A.spectral.toMeasure) ≤
      (A.partition (2*L) / A.scale^(2*L)) * Real.exp (A.secant L r * |x|) := by
  let m (n : ℕ) := A.partition n / A.scale^n
  have hp (n : ℕ) : 0 < m n := div_pos (A.partition_pos n) (pow_pos A.scale_pos n)
  have hlog (n : ℕ) : Real.log (m n) = A.pressure n - n * Real.log A.scale := by
    rw [show m n = A.partition n / A.scale^n from rfl, Real.log_div (A.partition_pos _).ne'
      (pow_pos A.scale_pos _).ne', Real.log_pow, pressure]
  have h := Spectrum.moment_product_le A.spectral.toMeasure (m := m)
    (fun n => (A.spectral_moment n).symm) hp hr hrL hx
  have hi : 0 ≤ ∫ y, y.val ^ ((2 : ℝ)*L + 2*x) ∂A.spectral.toMeasure :=
    integral_nonneg fun y => Real.rpow_nonneg y.property.1 _
  rw [← Real.sqrt_mul hi, Real.sqrt_le_left (mul_pos (hp (2*L)) (Real.exp_pos _)).le]
  refine h.trans_eq ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
  congr 2
  rw [hlog, hlog, hlog, secant, Nat.cast_sub (by omega : 2*r ≤ 2*L)]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Transfer
end
end
