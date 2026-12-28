module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Response
import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Result
import ONModel3D.StatisticalMechanics.Susceptibility.Velocity.Result
import Mathlib.Tactic.FieldSimp

/-! The positive field at which the square of the field times volume
times zero-field susceptibility is one. At this dose the planar phase
comparison gives a uniform lower bound for the true magnetization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open MeasureTheory NonGaussian Threshold
open StatisticalMechanics.Susceptibility hiding boxSum

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s t : ℕ} {B : ℝ}

/-- The physical dose uses the full dot-product sum in the centered cube. -/
def dose (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) : ℝ :=
  1 / ((s : ℝ)^3 * Real.sqrt (boxDensity ν s))

theorem dose_pos (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) :
    0 < dose ν s := by
  have hu := boxDensity_pos hν hs
  unfold dose
  positivity

theorem dose_mul (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) :
    dose ν s * boxSum ν s = Real.sqrt (boxDensity ν s) := by
  have hu := boxDensity_pos hν hs
  have hr : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [dose, div_mul_eq_mul_div, div_eq_iff (by positivity), one_mul,
    mul_left_comm, ← sq, Real.sq_sqrt hu.le, boxDensity, mul_div_cancel₀ _ (by positivity)]

theorem dose_sq (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) :
    dose ν s ^ 2 * (s : ℝ)^3 * boxSum ν s = 1 := by
  have hu := boxDensity_pos hν hs
  have hr : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  rw [show dose ν s ^ 2 * (s : ℝ)^3 * boxSum ν s =
      dose ν s * ((s : ℝ)^3 * (dose ν s * boxSum ν s)) by ring,
    dose_mul hν hs, dose, one_div, inv_mul_cancel₀ (by positivity)]

theorem dose_le_one (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) :
    dose ν s ≤ 1 := by
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (Nat.one_le_cast.mpr hs : (1 : ℝ) ≤ s) (n := 3)) (one_le_boxSum hν s)
  have hh := mul_le_mul_of_nonneg_left h (sq_nonneg (dose ν s))
  rw [mul_one, ← mul_assoc, dose_sq hν hs] at hh
  nlinarith only [hh]

theorem dose_test_iff (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) :
    magnet (dose ν s) ≤ B * Real.sqrt (boxDensity ν s) ↔
    Moment.mass (dose ν s) ≤ B * boxSum ν s := by
  have hh := dose_pos hν hs
  rw [ward hh, ← dose_mul hν hs, mul_left_comm B, mul_le_mul_iff_right₀ hh]

/-- No regular-growth assumption enters the lower bound. In particular
the diagonal contribution in the finite-volume spike estimate can be
absorbed uniformly even at the first few radii. -/
theorem dose_lower (hν : IsFreeBoundaryState betaChi ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 1 ≤ s →
      c * Real.sqrt (boxDensity ν s) ≤ magnet (dose ν s) := by
  obtain ⟨C,hC,hRay⟩ := Ray.bound
  obtain ⟨D,hD,hstep⟩ := Velocity.steps hC hRay
  have hm := mass_pos (h := 1) zero_lt_one
  refine ⟨(D * ((Moment.mass 1)⁻¹ + 1))⁻¹,by positivity,fun s hs => ?_⟩
  have hh := dose_pos hν hs
  have ht := (hstep _ hh s hs).1
  rw [Scaling.Record.Axis.moment_eq hν] at ht
  have hlo : 1 ≤ (Moment.mass 1)⁻¹ * Moment.mass (dose ν s) := by
    rw [le_inv_mul_iff₀ hm, mul_one]
    exact mass_anti hh (dose_le_one hν hs)
  rw [ward hh, ← dose_mul hν hs, mul_left_comm, mul_le_mul_iff_right₀ hh,
    inv_mul_le_iff₀ (by positivity), mul_assoc, add_mul, one_mul]
  exact (ht (dose_sq hν hs).le).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hlo _) hD.le)

/-- The axial normalization may be used to verify the box test. Only the
upper axial bound is needed, since decreasing the dose decreases the
magnetization, and increasing it decreases the transverse susceptibility. -/
theorem dose_of_axis (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B)
    (ht : ∀ s : ℕ, 1 ≤ s →
      magnet (1 / ((s : ℝ)^3 * Real.sqrt (axial ν s))) ≤ B * Real.sqrt (axial ν s)) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ s : ℕ, 1 ≤ s →
      magnet (dose ν s) ≤ D * Real.sqrt (boxDensity ν s) := by
  let C := max 1 Critical.pointDecayConstant
  have hC : 1 ≤ C := le_max_left ..
  have hB' := zero_lt_one.trans_le hB
  refine ⟨B * C,one_le_mul_of_one_le_of_one_le hB hC,fun s hs => ?_⟩
  let a := Real.sqrt (axial ν s)
  let b := Real.sqrt (boxDensity ν s)
  let k := 1 / ((s : ℝ)^3 * a)
  have ha : 0 < a := Real.sqrt_pos.mpr (axial_pos hν s)
  have hb : 0 < b := Real.sqrt_pos.mpr (boxDensity_pos hν hs)
  have hr : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hk : 0 < k := by unfold k; positivity
  have hh := dose_pos hν hs
  have ht' : magnet k ≤ B * a := ht s hs
  rcases le_total a b with h|h
  · have hle : dose ν s ≤ k := one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left h (by positivity))
    exact ((magnet_mono hh hle).trans ht').trans (mul_le_mul
      (le_mul_of_one_le_right hB'.le hC) h ha.le (by positivity))
  have hle : k ≤ dose ν s := one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left h (by positivity))
  have hs' : a ^ 2 ≤ C * b ^ 2 := by
    rw [show a ^ 2 = axial ν s from Real.sq_sqrt (axial_pos hν s).le,
      show b ^ 2 = boxDensity ν s from Real.sq_sqrt (boxDensity_pos hν hs).le]
    refine (axial_upper hν hs).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (boxDensity_pos hν hs).le
  have hm := (magnet_ratio_anti hk hle).trans (div_le_div_of_nonneg_right ht' hk.le)
  change magnet (dose ν s) / (1 / ((s : ℝ)^3 * b)) ≤ B * a / (1 / ((s : ℝ)^3 * a)) at hm
  simp only [one_div, div_inv_eq_mul] at hm
  apply le_of_mul_le_mul_right _ (show 0 < (s : ℝ)^3 * b by positivity)
  exact hm.trans (by
    change B * a * ((s : ℝ)^3 * a) ≤ B * C * b * ((s : ℝ)^3 * b)
    linarith only [mul_le_mul_of_nonneg_left hs' (show 0 ≤ B * (s : ℝ)^3 by positivity)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
