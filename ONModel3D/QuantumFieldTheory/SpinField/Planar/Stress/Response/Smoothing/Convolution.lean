module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Smoothing.Kernel

/-! Convolution of a magnetic test with the signed radial kernel.
The exact seventh-order estimate is uniform in the spatial coordinate,
including when the center lies on a cell boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff


/-- The integration variable is in units of the smoothing length. -/
def convolve (f : RealTest) (h : ℝ) (x : Point 2) : ℝ :=
  ∫ y, kernel y * f (x - h • y)

theorem convolve_zero (f : RealTest) (x : Point 2) : convolve f 0 x = f x := by
  simp only [convolve, zero_smul, sub_zero, integral_mul_const, kernel_mass, one_mul]

theorem convolution_error (f : RealTest) (h : ℝ) (x : Point 2) :
    |convolve f h x - f x| ≤ SchwartzMap.seminorm ℝ 0 7 f * |h| ^ 7 := by
  let g := fun y : Point 2 => f (x - h • y)
  let w (y : Point 2) := ∑ k ∈ Finset.range 7, weight k * g (dilation k • y)
  have hg : Continuous g := f.continuous.comp (by fun_prop)
  have hw : Continuous w := continuous_finsetSum _ fun k _ =>
    continuous_const.mul (hg.comp (show Continuous (fun y : Point 2 => dilation k • y) by
      fun_prop))
  have hd : Integrable density := smooth_density.continuous.integrable_of_hasCompactSupport compact_density
  have he : convolve f h x - f x = ∫ y, density y * (w y - f x) := by
    have hi : Integrable (fun y => density y * w y) := (smooth_density.continuous.mul hw).integrable_of_hasCompactSupport
      compact_density.mul_right
    simp only [mul_sub]
    rw [integral_sub hi (hd.mul_const _), integral_mul_const, density_mass, one_mul]
    exact congrArg (· - f x) (integrate hg)
  rw [he, ← Real.norm_eq_abs]
  let C := SchwartzMap.seminorm ℝ 0 7 f * |h| ^ 7
  refine (norm_integral_le_of_norm_le (hd.mul_const C)
    (ae_of_all _ fun y => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (density_nonneg y), Real.norm_eq_abs]
    by_cases hy : density y = 0
    · simp only [hy, zero_mul, le_rfl]
    refine mul_le_mul_of_nonneg_left ?_ (density_nonneg y)
    have hh := weighted_error f x (-(h • y))
    have hu : w y = ∑ k ∈ Finset.range 7, weight k * f (x + dilation k • -(h • y)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_neg, ← sub_eq_add_neg, smul_comm]
    rw [hu]
    refine hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 7)
      (apply_nonneg _ _))
    have hb := density_support (subset_tsupport _ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at hb
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  · rw [integral_mul_const, density_mass, one_mul]

theorem convolve_integral (f : RealTest) (h : ℝ) (x : Point 2) :
    convolve f h x = ∫ y in tsupport kernel, kernel y * f (x - h • y) := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hy => mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _)).symm

theorem convolve_smooth (f : RealTest) (h : ℝ) : ContDiff ℝ ∞ (convolve f h) := by
  let F (x y : Point 2) := kernel y * f (x - h • y)
  have hs : ContDiff ℝ ∞ F.uncurry :=
    (smooth_kernel.comp contDiff_snd).mul ((f.smooth _).comp
      (show ContDiff ℝ ∞ (fun p : Point 2 × Point 2 => p.1 - h • p.2) by fun_prop))
  rw [show convolve f h = (fun x => ∫ y in tsupport kernel, F x y) from
    funext (convolve_integral f h)]
  exact ContDiff.parametric_integral (f := F) compact_kernel (Set.Subset.refl _)
    compact_kernel.isCompact.measure_lt_top.ne hs

theorem convolve_support (f : RealTest) (h : ℝ) :
    tsupport (convolve f h) ⊆ Metric.cthickening (7 * |h|) (tsupport ⇑f) := by
  refine closure_minimal ?_ Metric.isClosed_cthickening
  intro x hx
  by_contra hc
  apply hx
  rw [convolve_integral]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (isClosed_tsupport kernel).measurableSet] with y hy
  have hd := kernel_support hy
  rw [Metric.mem_closedBall, dist_zero_right] at hd
  apply mul_eq_zero_of_right
  exact image_eq_zero_of_notMem_tsupport fun hf =>
    hc (Metric.mem_cthickening_of_dist_le x (x - h • y) _ _ hf (by
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)))

theorem convolve_compact {f : RealTest} (hf : HasCompactSupport ⇑f) (h : ℝ) :
    HasCompactSupport (convolve f h) :=
  hf.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) (convolve_support f h)

def test (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) : RealTest :=
  (convolve_compact hf h).toSchwartzMap (convolve_smooth f h)

theorem test_apply (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) (x : Point 2) :
    test f hf h x = convolve f h x := rfl

theorem test_derivative (i : Fin 3) (f : RealTest) (hf : HasCompactSupport ⇑f) (h : ℝ) :
    axisDerivative i (test f hf h) = test (axisDerivative i f) (compact_axisDerivative i hf) h := by
  apply SchwartzMap.ext
  intro x
  let F (x y : Point 2) := kernel y * f (x - h • y)
  have hs : ContDiff ℝ 1 F.uncurry :=
    ((smooth_kernel.of_le (by simp)).comp contDiff_snd).mul ((f.smooth _).comp
      (show ContDiff ℝ 1 (fun p : Point 2 × Point 2 => p.1 - h • p.2) by fun_prop))
  have hd := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := F)
    (univ_mem : Set.univ ∈ 𝓝 x) compact_kernel (μ := volume)
    compact_kernel.isCompact.measure_lt_top.ne (Set.Subset.refl _) hs.contDiffOn
  have he (y : Point 2) :
      fderiv ℝ (fun x => F x y) x = kernel y • fderiv ℝ f (x - h • y) := by
    have hh := f.differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (h • y))
    exact (hh.const_smul (kernel y)).fderiv
  have hi : IntegrableOn (fun y => kernel y • fderiv ℝ f (x - h • y)) (tsupport kernel) :=
    ContinuousOn.integrableOn_compact compact_kernel
      (smooth_kernel.continuous.smul (((f.smooth ⊤).continuous_fderiv (by simp)).comp
        (show Continuous (fun y : Point 2 => x - h • y) by fun_prop))).continuousOn
  change fderiv ℝ (convolve f h) x (Pi.single i 1) = convolve (axisDerivative i f) h x
  rw [show convolve f h = (fun x => ∫ y in tsupport kernel, F x y) from
    funext (convolve_integral f h), hd.fderiv, convolve_integral]
  simp_rw [he]
  exact ContinuousLinearMap.integral_apply hi _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Smoothing
end
