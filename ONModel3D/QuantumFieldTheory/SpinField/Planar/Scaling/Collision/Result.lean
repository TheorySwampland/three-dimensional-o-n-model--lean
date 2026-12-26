module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Strict

/-! Strict scaling dimension and all same-sign collisions in the
complex two-point normalization of the free XY field. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction NonGaussian Filter MeasureTheory

/-- A nonzero full weak limit in any positive unit gives a single
normalization for the strict exponent, local square convergence and
vanishing higher same-sign collisions. No inversion law is assumed. -/
theorem strict_dimension_and_collisions
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hfull : HasFullLimit ν S) :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (Δ : ℝ),
      1 / 2 < Δ ∧ Δ < 3 / 4 ∧ HasFieldLimit atBot (law ν S z) μ ∧
      IsNondegenerate μ ∧ HasNonGaussianMarginal μ ∧ Scales μ Δ ∧
      UnitCovariance μ Δ ∧ LocalSquare ν z Δ ∧ VanishingCollisions μ := by
  obtain ⟨z,μ,Δ,h,hg,hu⟩ := exists_unit hν hS hfull
  obtain ⟨hs,hL,hv⟩ := h.consequences hg (h.double hg hu)
  exact ⟨z,μ,Δ,h.lower,hs,h.limit,h.nondegenerate,h.marginal,h.scales,hu,hL,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
