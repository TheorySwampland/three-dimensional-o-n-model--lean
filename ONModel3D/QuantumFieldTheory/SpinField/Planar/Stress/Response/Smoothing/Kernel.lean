module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Radial
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The signed, radial smoothing kernel. Seven concentric dilates give exact
vanishing for every moment of positive degree less than seven. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open QFTInfra.CFT


/-- The volume-normalized dilation. -/
def dilate (k : ℕ) (y : Point 2) : ℝ :=
  ((dilation k) ^ 3)⁻¹ * density ((dilation k)⁻¹ • y)

theorem smooth_dilate (k : ℕ) : ContDiff ℝ ∞ (dilate k) :=
  contDiff_const.mul (smooth_density.comp (show ContDiff ℝ ∞
    (fun y : Point 2 => (dilation k)⁻¹ • y) by fun_prop))

theorem dilate_support (k : ℕ) :
    tsupport (dilate k) ⊆ Metric.closedBall 0 (dilation k) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  have hd := density_support (subset_tsupport _ (right_ne_zero_of_mul hy))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr (dilation_pos k).le), inv_mul_le_iff₀ (dilation_pos k), mul_one] at hd
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hd)

theorem compact_dilate (k : ℕ) : HasCompactSupport (dilate k) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (dilate_support k)

/-- Apply dilation to an arbitrary real continuous test. -/
theorem integral_dilate (k : ℕ) (g : Point 2 → ℝ) :
    (∫ y, dilate k y * g y) = ∫ y, density y * g (dilation k • y) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : Point 2 => density y * g (dilation k • y)) (dilation_pos k).le
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [hd, smul_eq_mul, smul_inv_smul₀ (dilation_pos k).ne'] at h
  unfold dilate
  simp only [mul_assoc, integral_const_mul, h, inv_mul_cancel_left₀
    (pow_ne_zero 3 (dilation_pos k).ne')]

/-- Signed kernel in dimension three, with the physical scaling applied
only when the magnetic field is sampled. -/
def kernel (y : Point 2) : ℝ := ∑ k ∈ Finset.range 7, weight k * dilate k y

theorem smooth_kernel : ContDiff ℝ ∞ kernel :=
  ContDiff.sum fun k _ => contDiff_const.mul (smooth_dilate k)

theorem kernel_radial {x y : Point 2} (h : radius x = radius y) : kernel x = kernel y := by
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dilate
  congr 2
  apply density_radial
  rw [Geometry.radius_smul (inv_nonneg.mpr (dilation_pos k).le),
    Geometry.radius_smul (inv_nonneg.mpr (dilation_pos k).le), h]

theorem kernel_invariant {A : Tensor} (hA : A.transpose * A = 1) (x : Point 2) :
    kernel (A.mulVec x) = kernel x :=
  kernel_radial (Geometry.radius_mulVec hA x)

theorem kernel_support : tsupport kernel ⊆ Metric.closedBall 0 7 := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  by_contra h
  apply hx
  apply Finset.sum_eq_zero
  intro k hk
  have hle : dilation k ≤ 7 := by
    unfold dilation
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
    (fun ht => h (Metric.closedBall_subset_closedBall hle (dilate_support k ht))))

theorem compact_kernel : HasCompactSupport kernel :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) kernel_support

theorem integrate {g : Point 2 → ℝ} (hg : Continuous g) :
    (∫ y, kernel y * g y) = ∫ y, density y * ∑ k ∈ Finset.range 7,
      weight k * g (dilation k • y) := by
  have hi (k : ℕ) : Integrable (fun y => weight k * (dilate k y * g y)) :=
    (((smooth_dilate k).continuous.mul hg).integrable_of_hasCompactSupport
      (compact_dilate k).mul_right).const_mul _
  have hj (k : ℕ) :
      Integrable (fun y : Point 2 => weight k * (density y * g (dilation k • y))) :=
    ((smooth_density.continuous.mul (hg.comp (show Continuous
      (fun y : Point 2 => dilation k • y) by fun_prop)))
      |>.integrable_of_hasCompactSupport compact_density.mul_right).const_mul _
  unfold kernel
  simp only [Finset.sum_mul, mul_assoc, Finset.mul_sum, mul_left_comm (density _)
    (weight _)]
  rw [integral_finsetSum _ (fun k _ => hi k), integral_finsetSum _ (fun k _ => hj k)]
  simp only [integral_const_mul, integral_dilate]

theorem kernel_mass : (∫ x, kernel x) = 1 := by
  have h := integrate (g := fun _ => 1) continuous_const
  simpa only [mul_one, weight_sum, density_mass] using h

theorem kernel_moment {j : ℕ} (hj : 0 < j) (h : j < 7) (i : Fin j → Fin 3) :
    (∫ y, kernel y * ∏ m, y (i m)) = 0 := by
  have he (y : Point 2) :
      (∑ k ∈ Finset.range 7, weight k * ∏ m, (dilation k • y) (i m)) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const,
      ← mul_assoc, ← Finset.sum_mul, weight_power h, zero_pow hj.ne', zero_mul]
  rw [integrate (g := fun y => ∏ m, y (i m)) (by fun_prop)]
  simp only [he, mul_zero, integral_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
