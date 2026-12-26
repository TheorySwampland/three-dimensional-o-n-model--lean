module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A small ball around the moving source has a uniform cost, since
the integral of the translated singularity is independent of its
center. Outside it only the mass of the second window is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation Metric
open scoped Topology

variable {Δ : ℝ}

theorem small_ball (hd : 0 < Δ) (hd' : Δ < 3/2) :
    Tendsto (fun r : ℝ => ∫ u in closedBall (0 : Point 2) r, radius u ^ (-2 * Δ))
      (𝓝 0) (𝓝 0) := by
  let F (r : ℝ) := (closedBall (0 : Point 2) r).indicator (fun u => radius u ^ (-2 * Δ))
  have hi (r : ℝ) : Integrable (F r) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      ((Pencil.locally_integrable_power hd hd').integrableOn_isCompact
        (isCompact_closedBall _ _))
  have hm : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ᵐ u, ‖F r u‖ ≤ ‖F 1 u‖ := by
    filter_upwards [ge_mem_nhds zero_lt_one] with r hr
    refine Eventually.of_forall fun u => ?_
    unfold F
    by_cases hu : u ∈ closedBall (0 : Point 2) r
    · rw [Set.indicator_of_mem hu,Set.indicator_of_mem (closedBall_subset_closedBall hr hu)]
    rw [Set.indicator_of_notMem hu,norm_zero]
    exact norm_nonneg _
  have hl : ∀ᵐ u, Tendsto (fun r => F r u) (𝓝 0) (𝓝 0) := by
    filter_upwards [volume.ae_ne (0 : Point 2)] with u hu
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [gt_mem_nhds (norm_pos_iff.mpr hu)] with r hr
    exact (Set.indicator_of_notMem (show u ∉ closedBall (0 : Point 2) r by
      rwa [mem_closedBall,dist_zero_right,not_le]) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0 : ℝ)) (fun u => ‖F 1 u‖)
    (Eventually.of_forall fun r => (hi r).aestronglyMeasurable) hm (hi 1).norm hl
  simpa only [F, integral_indicator measurableSet_closedBall, integral_zero] using ht

theorem potential_split (hd : 0 < Δ) (hd' : Δ < 3/2) {g : RealTest} (hg : Window g)
    {B : ℝ} (hb : ∀ y, g y ≤ B) {r : ℝ} (hr : 0 < r) (x : Point 2) :
    (∫ y, powerKernel Δ x y * g y) ≤ r ^ (-2 * Δ) * (∫ y, g y) +
      B * ∫ u in closedBall (0 : Point 2) r, radius u ^ (-2 * Δ) := by
  let K := (closedBall x r).indicator (powerKernel Δ x)
  have hi : Integrable K :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (Pencil.kernel_ball_integrable hd hd' x r)
  have he (y : Point 2) : powerKernel Δ x y * g y ≤ r ^ (-2 * Δ) * g y + B * K y := by
    unfold K
    by_cases hy : y ∈ closedBall x r
    · rw [Set.indicator_of_mem hy, mul_comm B]
      exact (mul_le_mul_of_nonneg_left (hb y) (Pencil.kernel_nonneg _ _ _)).trans
        (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hr.le _) (hg.2 y)))
    rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hy
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr
      ((not_le.mp hy).le.trans (norm_le_radius _)) (by linarith only [hd])) (hg.2 y)
  have htail : Integrable (fun y => r ^ (-2 * Δ) * g y) := g.integrable.const_mul _
  refine (integral_mono (Pencil.potential_le hd hd' hg x).1
    (htail.add (hi.const_mul B)) he).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add htail (hi.const_mul B), integral_const_mul, integral_const_mul]
  unfold K
  rw [integral_indicator measurableSet_closedBall, Pencil.kernel_ball_integral]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
