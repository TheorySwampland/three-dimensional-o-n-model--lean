module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Monomial
public import ONModel3D.StatisticalMechanics.BondTransform
import Mathlib.Tactic.Linarith

/-! Finite feature approximations of the spin bond kernel in
embedding/polynomial.md, lines 26–32 and 53–73. The norm convergence
of the exponential series gives a common cutoff for all spin pairs. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open Filter QuantumFieldTheory.SpinField.Critical.Tail
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem spin_unit (N : ℕ+) (x : Spin N) :
    ∑ j, (spinCoordinate N j x)^2 = 1 := by
  change ∑ j, (x.val j)^2 = 1
  rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]

theorem norm_vector_le (hβ : 0 < β) (M : ℕ) (x : Spin N) :
    ‖vector β (spinCoordinate N) M x‖ ≤ Real.sqrt (Real.exp β) := by
  apply Real.le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq]
  exact feature_sq_sum_le hβ (spinCoordinate N) (spin_unit N) M x

theorem abs_partialKernel_le (hβ : 0 < β) (M : ℕ) (x y : Spin N) :
    |Layer.partialKernel β (spinCoordinate N) M x y| ≤ Real.exp β := by
  rw [← inner_vector hβ]
  refine (abs_real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul (norm_vector_le hβ M x) (norm_vector_le hβ M y)
    (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Real.exp_pos β).le)

theorem eventually_partialKernel_close (N : ℕ+) (β : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ x y : Spin N,
      |Layer.partialKernel β (spinCoordinate N) M x y - Real.exp (β * ⟪x.val,y.val⟫_ℝ)| < ε := by
  have ht : Tendsto (Layer.partialKernel β (spinCoordinate N)) atTop (𝓝 (bondKernel N β)) :=
    Layer.partialKernel_tendsto β (spinCoordinate N)
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (bondKernel N β) hε)] with M hM x y
  have hd := Metric.mem_ball.mp hM
  rw [← bondKernel_apply, ← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist y).trans_lt
    ((ContinuousMap.dist_apply_le_dist x).trans_lt hd)

theorem tendsto_partialKernel (β : ℝ) (x y : Spin N) :
    Tendsto (fun M => Layer.partialKernel β (spinCoordinate N) M x y)
      atTop (𝓝 (Real.exp (β * ⟪x.val,y.val⟫_ℝ))) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_partialKernel_close N β hε] with M hM
  rw [Real.dist_eq]
  exact hM x y

theorem eventually_partialKernel_ge (N : ℕ+) (hβ : 0 < β) :
    ∀ᶠ M in atTop, ∀ x y : Spin N,
      Real.exp (-β) / 2 ≤ Layer.partialKernel β (spinCoordinate N) M x y := by
  filter_upwards [eventually_partialKernel_close N β (half_pos (Real.exp_pos (-β)))]
    with M hM x y
  have ha : |⟪x.val,y.val⟫_ℝ| ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere, mul_one] using abs_real_inner_le_norm x.val y.val
  have he : Real.exp (-β) ≤ Real.exp (β * ⟪x.val,y.val⟫_ℝ) := by
    apply Real.exp_le_exp.mpr
    simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hβ.le
  linarith only [he, (abs_lt.mp (hM x y)).1]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
end
