module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Seminorm

/-! An interior root can be tested after replacing its prior by the
wall law. A remote root is tested with its unconditioned difference
from the smaller table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics

variable {I : Type} [Fintype I] {r : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : I × Fin 2 → Observable}
    {V : I → Axis → Fin 2 → Observable} {i : I} {b : Axis}

theorem noiseScore_wall_le (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a j, Measurable (V k a j))
    (hi : ∀ j, Integrable (V i b j) ν.toMeasure)
    (hd : Integrable
      (noiseScore ν S V i b - wallScore (box (r - 1)) S V i b) ν.toMeasure) :
    wallReading ν (noiseScore ν S V i b) r ≤
      ∫ σ, |noiseScore ν S V i b σ - wallScore (box (r - 1)) S V i b σ| ∂ν.toMeasure := by
  have hw := preservesWall_state hν r
  refine hw.bound_of_zero (noiseScore_zero hS hV hi).1 hd ?_
  filter_upwards [ae_all_iff.mpr (fun j => hw.ae_integrable (hi j))] with σ hσ
  exact wallScore_zero hS hV σ hσ

variable {J : Type} [Fintype J] {T : J × Fin 2 → Observable}
    {W : J → Axis → Fin 2 → Observable} {j : J}

/-- Interior position in both tables. The same exterior configuration
is used in the two Gibbs priors. -/
theorem near_change (hν : IsFreeBoundaryState betaChi ν)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a u, Measurable (V k a u))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ k a u, Measurable (W k a u))
    (hi : ∀ u, Integrable (V i b u) ν.toMeasure)
    (hj : ∀ u, Integrable (W j b u) ν.toMeasure)
    (hd : Integrable
      (noiseScore ν S V i b - wallScore (box (r - 1)) S V i b) ν.toMeasure)
    (he : Integrable
      (noiseScore ν T W j b - wallScore (box (r - 1)) T W j b) ν.toMeasure) :
    wallReading ν (noiseScore ν S V i b - noiseScore ν T W j b) r ≤
      (∫ σ, |noiseScore ν S V i b σ - wallScore (box (r - 1)) S V i b σ| ∂ν.toMeasure) +
      (∫ σ, |noiseScore ν T W j b σ - wallScore (box (r - 1)) T W j b σ| ∂ν.toMeasure) :=
  ((preservesWall_state hν r).sub_le (noiseScore_zero hS hV hi).1
    (noiseScore_zero hT hW hj).1).trans
    (add_le_add (noiseScore_wall_le hν hS hV hi hd) (noiseScore_wall_le hν hT hW hj he))

/-- At a remote position only the difference of the two unconditioned
predictions is required. -/
theorem far_change (hν : IsFreeBoundaryState betaChi ν) (r : ℕ)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ k a u, Measurable (V k a u))
    (hT : ∀ u, Measurable (T u)) (hW : ∀ k a u, Measurable (W k a u))
    (hi : ∀ u, Integrable (V i b u) ν.toMeasure)
    (hj : ∀ u, Integrable (W j b u) ν.toMeasure) :
    wallReading ν (noiseScore ν S V i b - noiseScore ν T W j b) r ≤
      ∫ σ, |noiseScore ν S V i b σ - noiseScore ν T W j b σ| ∂ν.toMeasure :=
  (preservesWall_state hν r).bound ((noiseScore_zero hS hV hi).1.sub
    (noiseScore_zero hT hW hj).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
