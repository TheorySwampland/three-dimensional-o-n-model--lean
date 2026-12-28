module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Affine

/-! # Average affine cost for heterogeneous reports

Each old row is allowed its own bound on the mean variation. All
geometric data and the choice of deleted sensor stay fixed during
the average over heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open scoped ENNReal

open Chain.Table Matrix

variable {I K : Type} [Fintype I] [Fintype K]
    {U : Type} [MeasurableSpace U] {μ : Measure U} {q : U → K → Axis → ℝ}

theorem integrable_cost (y : K → Point 2) (A : Tensor)
    (h : ∀ j b, Integrable (fun u => q u j (0,b)) μ) :
    Integrable (fun u => affineCost y A (q u)) μ :=
  integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ =>
    (h j b).const_mul |(A *ᵥ y j) b|

theorem average_cost (y : K → Point 2) (A : Tensor)
    (h : ∀ j b, Integrable (fun u => q u j (0,b)) μ) :
    (∫ u, affineCost y A (q u) ∂μ) =
      affineCost y A (fun j b => ∫ u, q u j b ∂μ) := by
  unfold affineCost
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun b _ =>
    (h j b).const_mul |(A *ᵥ y j) b|]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun b _ => (h j b).const_mul |(A *ᵥ y j) b|]
  exact Finset.sum_congr rfl fun b _ => integral_const_mul _ _

theorem distance_integrable (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Family I) (Y : Family K) (k : ℕ) (D : ℝ) (j : K) (b : Axis) :
    Integrable (fun ω => distance ν r e X Y (level k D ω) j b) law.toMeasure :=
  ((distance_test ν r e X Y j b).comp (show Measurable (level k D) from
    Measurable.of_eval (measurable_level k D))).integrable _

theorem affine_mean (ν : Grid.Law) (r : ℕ) (e : Option K ≃ I)
    (X : Family I) (Y : Family K) (y : K → Point 2) (A : Tensor)
    (he : ∀ j x c, X.signal x (e (some j),c) = Y.signal x (j,c))
    {k : ℕ} {D : ℝ} {d : K → Axis → ℝ} (hd : ∀ j b, 0 ≤ d j (0,b))
    (h : ∀ j b, Budget k D (loss ν r e X Y j (0,b)) (d j (0,b))) :
    (∫ ω, affineCost y A (distance ν r e X Y (level k D ω)) ∂law.toMeasure) ≤
      affineCost y A d := by
  rw [average_cost y A (q := fun ω => distance ν r e X Y (level k D ω))
    (fun j b => distance_integrable ν r e X Y k D j (0,b))]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (distance_mean ν r e X Y j (0,b) (he j) (hd j b) (h j b))
      (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Distance
end
