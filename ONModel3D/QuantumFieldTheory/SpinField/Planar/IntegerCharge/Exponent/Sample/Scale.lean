module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactGap

/-! The ratio of mesh to test width fixes the inner box scale. Both
the shift to a positive part of the test and the lattice rounding
are small in physical coordinates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical Scaling.Collision QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable {D : ℝ} {i j m b : ℕ} {u : Spacing} {p : Point 2}

theorem scale (hD : 1 ≤ D) (hw : Width D m u) (hj : i + m = j) :
    1 / (16 * D * (2 : ℝ)^i) ≤ (step j).val / u.val ∧
      (step j).val / u.val ≤ 1 / (8 * D * (2 : ℝ)^i) := by
  have hu : 0 < u.val := u.property
  have he : (step j).val / u.val = 1 / (8 * (2 : ℝ)^i * (2^m * u.val)) := by
    simp only [step_eq, ← hj, pow_add, ← one_div, div_div, mul_assoc]
  rw [he]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    exact (mul_le_mul_of_nonneg_left hw.2 (by positivity : 0 ≤ 8 * (2 : ℝ)^i)).trans_eq
      (by ring)
  · apply one_div_le_one_div_of_le (by positivity)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hw.1 (by positivity)

theorem site_dist (a : Spacing) (x y : Site) :
    ‖latticePoint a.val x - latticePoint a.val y‖ = a.val * ‖x-y‖ := by
  simpa only [dist_eq_norm] using dist_sample_site a x y

theorem located (hD : 1 ≤ D) (hb : 64 * D^2 ≤ (2 : ℝ)^b) (hm : b + 10 ≤ m)
    (hj : i + m = j) (hw : Width D m u) (hp : ‖p‖ ≤ D) (X : Point 2) :
    Located j X (cell (step j) (X + u.val • p)) := by
  have hs : (step j).val ≤ 1 / 64 := by
    rw [step_eq, ← one_div]
    have ht := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 3 ≤ j by omega)
    apply one_div_le_one_div_of_le (by norm_num)
    linarith only [ht]
  have hu : u.val * D ≤ 1 / 64 := by
    have ht := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show b + 1 ≤ m by omega)
    rw [pow_succ] at ht
    rw [← mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 2^m), ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hw.2 (zero_le_one.trans hD)).trans ?_
    linarith only [hb,ht]
  rw [Located, ← dist_eq_norm]
  refine (dist_triangle _ (X + u.val • p) X).trans ?_
  rw [dist_eq_norm (X + u.val • p) X, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg u.property.le]
  exact (add_le_add ((rounded_dist ..).trans hs)
    ((mul_le_mul_of_nonneg_left hp u.property.le).trans hu)).trans_eq (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
