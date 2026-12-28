module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Dual

/-! Linear dependence of the noise-averaged table on an arbitrary
affine strain. The separately normalized cubic projectors recover the
same readings on symmetric trace-free matrices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Matrix


variable {P : Grid.Plan} {ν : Grid.Law} {a B D M ℓ K : ℝ} {r : ℕ}

def weights (P : Grid.Plan) (A : Tensor) (t : P.Ω) : Weight P.I := affine A (P.data t)

theorem weights_integrable (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) (A : Tensor) : WeightIntegrable P ν M (weights P A) := by
  let C := ∑ i, ∑ j, |A i j|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he (i j) : |A i j| ≤ C := by
    apply le_trans (Finset.single_le_sum (f := fun k => |A i k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))
    exact Finset.single_le_sum (f := fun k => ∑ l, |A k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact weight_integrable hp ha hB hM (show 0 ≤ 180 * C by positivity)
    (fun t => bounded_affine (hp.regular t).center hM hC he) (measurable_affine hp.measurable A)

def linear (ℓ K : ℝ) (hp : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B)
    (hM : 1 ≤ M) : Tensor →ₗ[ℝ] Observable where
  toFun A := raw ν ℓ M K P.law P.data (weights P A)
  map_add' A E := by
    have he : weights P (A+E) = weights P A + weights P E := by
      funext t n i b
      exact Chain.weight_add n A E _ _
    rw [he]
    exact raw_add (weights_integrable hp ha hB hM A)
      (weights_integrable hp ha hB hM E) ℓ K
  map_smul' d A := by
    have he : weights P (d • A) = d • weights P A := by
      funext t n i b
      exact Chain.weight_smul n A d _ _
    rw [he]
    exact raw_smul _ _ _ _ _ _ _

theorem linear_polarization (ℓ K : ℝ) (hp : P.Valid ν M a B D r)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (c : Part) :
    linear ℓ K hp ha hB hM (polarization c) = P.scalars ν ℓ M K c := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
