module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Group.Prod

/-! At exponent below three the power kernel is locally integrable.
Translation and reflection give the same integral on every closed ball
centered at the singularity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

open Critical.Interaction Collision MeasureTheory QFTInfra.Foundation Metric

variable {Δ : ℝ}

theorem kernel_nonneg (Δ : ℝ) (x y : Point 2) : 0 ≤ powerKernel Δ x y :=
  Real.rpow_nonneg (Real.sqrt_nonneg _) _

theorem locally_integrable_power (hd : 0 < Δ) (hd' : Δ < 3/2) :
    LocallyIntegrable (fun u : Point 2 => radius u ^ (-2 * Δ)) := by
  have hdim : Module.finrank ℝ (Point 2) = 3 := by simp [Point]
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 2 * Δ) (by omega)
    (by rw [hdim]; norm_num; linarith only [hd']) (Filter.Eventually.of_forall fun u => ?_)
    (Measurable.aestronglyMeasurable (by unfold radius; fun_prop))
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ((norm_nonneg _).trans (norm_le_radius u)) _),
    one_mul, neg_mul]
  by_cases he : u = 0
  · simp [he,radius]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr he) (norm_le_radius u) (by linarith only [hd])

private theorem shift_ball (Δ : ℝ) (x : Point 2) (r : ℝ) :
    (closedBall x r).indicator (powerKernel Δ x) =
      (closedBall (0 : Point 2) r).indicator (fun u => radius u ^ (-2 * Δ)) ∘ (x - ·) := by
  funext y
  have he : y ∈ closedBall x r ↔ x - y ∈ closedBall (0 : Point 2) r := by
    rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_comm y, dist_eq_norm]
  rw [Function.comp_apply]
  by_cases hy : y ∈ closedBall x r
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (he.mp hy)]
    rfl
  rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (he.not.mp hy)]

theorem kernel_ball_integrable (hd : 0 < Δ) (hd' : Δ < 3/2) (x : Point 2) (r : ℝ) :
    IntegrableOn (powerKernel Δ x) (closedBall x r) := by
  rw [← integrable_indicator_iff measurableSet_closedBall, shift_ball]
  refine (volume.measurePreserving_sub_left x).integrable_comp_of_integrable ?_
  rw [integrable_indicator_iff measurableSet_closedBall]
  exact (locally_integrable_power hd hd').integrableOn_isCompact (isCompact_closedBall _ _)

theorem kernel_ball_integral (Δ : ℝ) (x : Point 2) (r : ℝ) :
    (∫ y in closedBall x r, powerKernel Δ x y) =
      ∫ u in closedBall (0 : Point 2) r, radius u ^ (-2 * Δ) := by
  rw [← integral_indicator measurableSet_closedBall, shift_ball,
    ← integral_indicator measurableSet_closedBall]
  exact integral_sub_left_eq_self _ volume x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
