module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Limit

/-! The XY charge-two exponent under full weak convergence of the spin field. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory

/-- A nonzero full spin limit fixes one excess exponent α for lattice
charge two and for two independent same-sign collisions in the continuum. -/
theorem charge_two_exponent
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hfull : HasFullLimit ν S) :
    ∃ (z : Spacing → Spacing) (μ : FieldLaw 2) (Δ α : ℝ),
      HasFieldLimit atBot (law ν S z) μ ∧ Scales μ Δ ∧ Collision.UnitCovariance μ Δ ∧
      1 / 2 < Δ ∧ 0 < α ∧ 2 * Δ + α ≤ 3 / 2 ∧
      RatioExponent ν α ∧ TwoPointExponent ν (2 * Δ + α) ∧ FusionBounds μ α := by
  obtain ⟨z,μ,Δ,h⟩ := exists_magnetic hν hS hfull
  obtain ⟨α,ha,hd,hr,hy,hf,_⟩ := h.charge_law
  exact ⟨z,μ,Δ,α,h.limit,h.scales,h.unit,h.lower,ha,hd,hr,hy,hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
