module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Partition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Multiplier
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Period

/-! The source inequality (5) of embedding/polynomial.md, lines 83–88.
The linear edge differences sum to the positive Laplacian paired with
the site readings. The quadratic contribution is independent of the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open MeasureTheory StatMech.FrontierA
open scoped InnerProductSpace

variable {N : ℕ+} {k : ℕ}

def sourceKernel (β C : ℝ) (Q : Spin N → ℝ) (u : ℝ) (x y : Spin N) : ℝ :=
  Real.exp (β * ⟪x.val, y.val⟫_ℝ) * Real.exp (u * (Q x - Q y) - C * u ^ 2 / 2)

theorem partition_bond (N : ℕ+) (β : ℝ) (k : ℕ) :
    partition (fun _ (x y : Spin N) => Real.exp (β * ⟪x.val, y.val⟫_ℝ))
      (0 : DyadicTorus k → ℝ) = torusPartition N β (dyadicProjection k) := by
  simp only [partition, weight, torusPartition, torusWeight, torusEnergy,
    dyadicProjection_step, isingTorusStep, Finset.mul_sum, Real.exp_sum]

theorem partition_zero (β C : ℝ) (Q : Spin N → ℝ) (k : ℕ) :
    partition (sourceKernel β C Q) (0 : DyadicTorus k → ℝ) =
      torusPartition N β (dyadicProjection k) := by
  rw [← partition_bond]
  simp [partition, weight, sourceKernel]

theorem weight_sourceKernel (β C : ℝ) (Q : Spin N → ℝ) (g : DyadicTorus k → ℝ)
    (η : Periodic.Config N k) :
    Real.exp (∑ x, Infrared.torusLaplace g x * Q (η x)) * torusWeight β (dyadicProjection k) η =
      Real.exp (C * isingTorusDirichlet g / 2) * weight (sourceKernel β C Q) g η := by
  have h : (∑ x, Infrared.torusLaplace g x * Q (η x)) =
      isingTorusDirichletBilinear g (fun x => Q (η x)) := by
    simp only [Infrared.torus_dirichlet_laplace, Infrared.torusLaplace, Finset.sum_mul]
  rw [h]
  simp only [torusWeight, torusEnergy, dyadicProjection_step, isingTorusStep, weight, sourceKernel,
    ← Real.exp_sum, ← Real.exp_add, isingTorusDirichlet, isingTorusDirichletBilinear,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div, sq]
  congr 1
  ring

theorem integral_le_of_partition {β C : ℝ} {Q : Spin N → ℝ} (g : DyadicTorus k → ℝ)
    (h : partition (sourceKernel β C Q) g ≤ torusPartition N β (dyadicProjection k)) :
    (∫ η, Real.exp (∑ x, Infrared.torusLaplace g x * Q (η x))
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤ Real.exp (C * isingTorusDirichlet g / 2) := by
  rw [integral_torusLaw, div_le_iff₀ (torusPartition_pos N β (dyadicProjection k))]
  simp_rw [weight_sourceKernel β C Q g]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
