module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Velocity
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A cell centered at the lattice site has side one before rescaling.
Averaging a magnetic test preserves its smoothness and compact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff

def cube : Set (Point 2) := Metric.closedBall 0 (1 / 2)

theorem compact_cube : IsCompact cube := isCompact_closedBall _ _

theorem cube_mass : volume.real cube = 1 := by
  rw [cube, closedBall_pi _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Measure.real_def, volume_pi_pi]
  norm_num [Real.closedBall_eq_Icc, Real.volume_Icc]

theorem displacement {t : Point 2} (ht : t ∈ cube) (r : ℝ) : ‖r • t‖ ≤ |r| := by
  rw [norm_smul, Real.norm_eq_abs]
  have ht' : ‖t‖ ≤ 1 / 2 := by simpa only [cube, Metric.mem_closedBall, dist_zero_right] using ht
  exact mul_le_of_le_one_right (abs_nonneg _) (ht'.trans (by norm_num))

/-- The test is averaged over the centered physical cube. The integral is
in unit coordinates, so the cell-volume factor remains in the raw field. -/
def average (f : RealTest) (r : ℝ) (x : Point 2) : ℝ := ∫ t in cube, f (x + r • t)

theorem average_zero (f : RealTest) (x : Point 2) : average f 0 x = f x := by
  simp [average, cube_mass]

theorem average_smooth (f : RealTest) :
    ContDiff ℝ ∞ (fun p : ℝ × Point 2 => average f p.1 p.2) := by
  let F (p : ℝ × Point 2) (t : Point 2) := f (p.2 + p.1 • t)
  have hs : ContDiff ℝ ∞ F.uncurry :=
    (f.smooth _).comp (show ContDiff ℝ ∞
      (fun q : (ℝ × Point 2) × Point 2 => q.1.2 + q.1.1 • q.2) by fun_prop)
  exact ContDiff.parametric_integral (f := F) compact_cube (Set.Subset.refl _)
    compact_cube.measure_lt_top.ne hs

theorem average_support (f : RealTest) (r : ℝ) :
    tsupport (average f r) ⊆ Metric.cthickening |r| (tsupport ⇑f) := by
  refine closure_minimal ?_ Metric.isClosed_cthickening
  intro x hx
  by_contra h
  apply hx
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem compact_cube.measurableSet] with t ht
  exact image_eq_zero_of_notMem_tsupport fun hy =>
    h (Metric.mem_cthickening_of_dist_le x (x + r • t) _ _ hy
      (by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]; exact displacement ht r))

theorem average_compact {f : RealTest} (hf : HasCompactSupport ⇑f) (r : ℝ) :
    HasCompactSupport (average f r) :=
  hf.isCompact.cthickening.of_isClosed_subset (isClosed_tsupport _) (average_support f r)

theorem average_regular (f : RealTest) (r : ℝ) : ContDiff ℝ ∞ (average f r) :=
  (average_smooth f).comp (contDiff_const.prodMk contDiff_id)

def probe (f : RealTest) (hf : HasCompactSupport ⇑f) (r : ℝ) : RealTest :=
  (average_compact hf r).toSchwartzMap (average_regular f r)

theorem probe_apply (f : RealTest) (hf : HasCompactSupport ⇑f) (r : ℝ) (x : Point 2) :
    probe f hf r x = average f r x := rfl

theorem probe_derivative (i : Fin 3) (f : RealTest) (hf : HasCompactSupport ⇑f)
    (r : ℝ) (x : Point 2) :
    axisDerivative i (probe f hf r) x = average (axisDerivative i f) r x := by
  let F := fun y t : Point 2 => f (y + r • t)
  have hc : ContDiff ℝ 1 F.uncurry :=
    (f.smooth _).comp (show ContDiff ℝ 1
      (fun q : Point 2 × Point 2 => q.1 + r • q.2) by fun_prop)
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (f := F)
    (univ_mem : Set.univ ∈ 𝓝 x) compact_cube
    (μ := volume) compact_cube.measure_lt_top.ne (Set.Subset.refl _) hc.contDiffOn
  change fderiv ℝ (fun y => ∫ t in cube, F y t) x (Pi.single i 1) = _
  have he (t : Point 2) : fderiv ℝ (fun y => F y t) x = fderiv ℝ f (x + r • t) := by
    have hd := f.differentiableAt.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (r • t))
    exact hd.fderiv
  rw [h.fderiv]
  simp_rw [he]
  have hi : IntegrableOn (fun t => fderiv ℝ f (x + r • t)) cube :=
    ContinuousOn.integrableOn_compact compact_cube
      (((f.smooth ⊤).continuous_fderiv (by simp)).comp
        (show Continuous (fun t : Point 2 => x + r • t) by fun_prop)).continuousOn
  exact ContinuousLinearMap.integral_apply hi _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
