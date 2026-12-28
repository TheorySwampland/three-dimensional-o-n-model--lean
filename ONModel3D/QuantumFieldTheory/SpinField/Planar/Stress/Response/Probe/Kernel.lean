module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Sample

/-! The external magnetic window at one physical report scale. The
radial kernel is signed, and its first six moments vanish exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Metric


variable {h : ℝ} {f : RealTest}

def bump (h : ℝ) (x : Point 2) : ℝ :=
  (h ^ 3)⁻¹ * Smoothing.kernel (h⁻¹ • x)

theorem smooth_bump (h : ℝ) : ContDiff ℝ ∞ (bump h) :=
  contDiff_const.mul (Smoothing.smooth_kernel.comp (show ContDiff ℝ ∞
    (fun x : Point 2 => h⁻¹ • x) by fun_prop))

theorem support_bump (h : ℝ) : tsupport (bump h) ⊆ closedBall 0 (7 * |h|) := by
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  have hh : h ≠ 0 := by
    intro hz
    apply hy
    simp [bump, hz]
  have hb := Smoothing.kernel_support (subset_tsupport _ (right_ne_zero_of_mul hy))
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    inv_mul_le_iff₀ (abs_pos.mpr hh), mul_comm] at hb
  exact mem_closedBall.mpr (by rw [dist_zero_right]; exact hb)

theorem compact_bump (h : ℝ) : HasCompactSupport (bump h) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (support_bump h)

/-- The actual unshifted real test read by a probe. -/
def window (h : ℝ) : RealTest :=
  (compact_bump h).toSchwartzMap (smooth_bump h)

def profile (b : Spacing) (h : ℝ) : RealTest :=
  Cell.probe (window h) (compact_bump h) b.val

theorem compact_profile (b : Spacing) (h : ℝ) : HasCompactSupport ⇑(profile b h) :=
  Cell.average_compact (compact_bump h) b.val

theorem integrate_bump (hh : 0 < h) (g : Point 2 → ℝ) :
    (∫ y, bump h y * g y) = ∫ y, Smoothing.kernel y * g (h • y) := by
  have ht := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun y : Point 2 => Smoothing.kernel y * g (h • y)) hh.le
  have hd : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  simp only [hd, smul_eq_mul, smul_inv_smul₀ hh.ne'] at ht
  unfold bump
  simp only [mul_assoc, integral_const_mul, ht, inv_mul_cancel_left₀ (pow_ne_zero 3 hh.ne')]

theorem integrate_window (hh : 0 < h) (f : RealTest) (x : Point 2) :
    (∫ y, window h (x - y) * f y) = Smoothing.convolve f h x := by
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  exact integrate_bump hh (fun z => f (x - z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Probe
end
