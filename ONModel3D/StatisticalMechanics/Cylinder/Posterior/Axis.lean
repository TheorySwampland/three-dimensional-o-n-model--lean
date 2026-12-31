module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Identity
import all ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.VectorBound

/-! Pass the coordinate estimates for a centered sum to every unit
axis. Normalization before applying Jensen costs one factor N in the
quadratic exponent. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram Stiffness.Mark
open Real (exp)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [Fintype T] {μ : Measure (T → Spin N)} [IsFiniteMeasure μ]
  {S : Finset T} {W : ℝ}

theorem axis (v : Spin N)
    (h : ∀ (c : Fin N) (t : ℝ), (∫ σ, exp (t * ((∑ i ∈ S, (σ i).val c) -
      (S.card:ℝ) * torusMean σ c)) ∂μ) ≤ exp (W * t^2)) (t : ℝ) :
    (∫ σ, score S ⟪v.val,torusMean σ⟫_ℝ t (along v.val (vectors σ)) ∂μ) ≤
      exp (W * N.val * t^2) := by
  let Y (c : Fin N) (σ : T → Spin N) := (∑ i ∈ S, (σ i).val c) - (S.card:ℝ) * torusMean σ c
  let F (c : Fin N) (σ : T → Spin N) :=
    t * v.val c * Y c σ - W * N.val * t^2 * (v.val c)^2
  have hf (c) : Continuous (F c) := by
    have hY : Continuous (Y c) :=
      (continuous_finsetSum S fun i _ => (EuclideanSpace.proj c).continuous.comp
        (continuous_subtypeVal.comp (continuous_apply i))).sub
        (continuous_const.mul ((EuclideanSpace.proj c).continuous.comp (continuous_torusMean N T)))
    exact (hY.const_mul _).sub continuous_const
  have hv : ∑ c : Fin N, (v.val c)^2 = 1 := by
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using
      (show ‖v.val‖^2 = 1 by simp)
  have he (σ : T → Spin N) :
      (∑ c, F c σ) = t * ((∑ i ∈ S, along v.val (vectors σ) i) -
        S.card * ⟪v.val,torusMean σ⟫_ℝ) - W * N.val * t^2 := by
    rw [show (∑ c, F c σ) = (∑ c, t * v.val c * Y c σ) -
      W * N.val * t^2 * ∑ c : Fin N, (v.val c)^2 by
        simp only [F, Finset.sum_sub_distrib, Finset.mul_sum], hv, mul_one]
    simp only [Y, along, vectors, PiLp.inner_apply, Real.inner_apply, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := S)]
    simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [← div_le_one (Real.exp_pos _), ← integral_div]
  simp_rw [score, ← Real.exp_sub, ← he]
  refine PolynomialField.integral_exp_sum_le_one μ F hf fun c => ?_
  have hc (σ : T → Spin N) :
      (Fintype.card (Fin N) : ℝ) * F c σ =
        (N.val * t * v.val c) * Y c σ - W * (N.val * t * v.val c)^2 := by
    rw [Fintype.card_fin]
    unfold F
    ring
  simp_rw [hc, Real.exp_sub, integral_div]
  exact (div_le_one (Real.exp_pos _)).mpr (h _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
