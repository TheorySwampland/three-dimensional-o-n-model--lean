module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The crossing-bond Gram integral of embedding/polynomial.md, lines 75–83.
Expand the tensor coordinates before integration. Both copies of the
half volume use the same finite index set of coordinate choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField

open MeasureTheory

variable {X I J : Type*} [TopologicalSpace X] [MeasurableSpace X] [Fintype I] [Fintype J]
  (μ : Measure X)

def gramIntegral (f g : C(X, ℝ)) (a b : I → J → C(X, ℝ)) : ℝ :=
  ∫ x, ∫ y, f x * g y * ∏ i, (∑ j, a i j x * b i j y) ∂μ ∂μ

variable [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ]

theorem gramIntegral_sum [DecidableEq I] (f g : C(X, ℝ)) (a b : I → J → C(X, ℝ)) :
    gramIntegral μ f g a b =
      ∑ k : I → J, (∫ x, f x * ∏ i, a i (k i) x ∂μ) * (∫ y, g y * ∏ i, b i (k i) y ∂μ) := by
  let A (k : I → J) (x : X) := f x * ∏ i, a i (k i) x
  let B (k : I → J) (y : X) := g y * ∏ i, b i (k i) y
  have ha (k : I → J) : Integrable (A k) μ :=
    Continuous.integrable_of_hasCompactSupport
      (f.continuous.mul (continuous_finsetProd Finset.univ fun i _ => (a i (k i)).continuous))
      (.of_compactSpace _)
  have hb (k : I → J) : Integrable (B k) μ :=
    Continuous.integrable_of_hasCompactSupport
      (g.continuous.mul (continuous_finsetProd Finset.univ fun i _ => (b i (k i)).continuous))
      (.of_compactSpace _)
  have he (x y : X) : f x * g y * ∏ i, (∑ j, a i j x * b i j y) =
      ∑ k : I → J, A k x * B k y := by
    rw [Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib, mul_mul_mul_comm]
  have hi (x : X) : (∫ y, ∑ k : I → J, A k x * B k y ∂μ) =
      ∑ k : I → J, A k x * ∫ y, B k y ∂μ := by
    rw [integral_finsetSum _ fun k _ => (hb k).const_mul (A k x)]
    simp only [integral_const_mul]
  simp_rw [gramIntegral, he, hi]
  rw [integral_finsetSum _ fun k _ => (ha k).mul_const (∫ y, B k y ∂μ)]
  simp only [integral_mul_const, A, B]

theorem gram_polarization (f g : C(X, ℝ)) (a b : I → J → C(X, ℝ)) :
    2 * gramIntegral μ f g a b ≤ gramIntegral μ f f a a + gramIntegral μ g g b b := by
  classical
  rw [gramIntegral_sum, gramIntegral_sum, gramIntegral_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc, ← sq, ← sq]
  exact two_mul_le_add_sq _ _

theorem gram_sq_le (f g : C(X, ℝ)) (a b : I → J → C(X, ℝ)) :
    gramIntegral μ f g a b ^ 2 ≤ gramIntegral μ f f a a * gramIntegral μ g g b b := by
  classical
  rw [gramIntegral_sum, gramIntegral_sum, gramIntegral_sum]
  simp only [← sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField
