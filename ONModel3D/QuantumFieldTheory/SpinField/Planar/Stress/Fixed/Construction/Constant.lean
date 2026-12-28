module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower

/-!
# Two constant units from a microscopic tensor

The same cell Ward test determines the limits in both irreducible
parts. It has no free choice of magnetic unit or normalization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

/-- A microscopic sequence and its measured Ward property. Neither a
limiting coefficient nor a continuum stress tensor is part of the data. -/
structure CellResponse (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Q : Response.Microscopic) : Prop where
  symmetry : ∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0
  estimate : ∀ p, TrueResponse p (Response.projection Q p)
  ward : Response.Cell.WardLimit ν z Q

variable {Q : Response.Microscopic}

theorem CellResponse.normalize (hq : CellResponse ν z Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hl : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hf : ∀ p, ∃ ε C : ℝ, 0 < ε ∧ FiniteComparison ν Δ p ε C ∧ MeterBound ν Δ p ε) :
    ∃ l, HasConstantNormalization ν S z Δ B G T D l ∧
      ∀ p, Tendsto (responseCoefficient D p (Response.projection Q p)) atTop (𝓝 (l p)⁻¹) ∧
        Response.Rate Δ B z D p (Response.projection Q p) (l p) :=
  hl.constant_of_cell hν hS h (wall_of_twist hν ht) (spin_of_twist hν hS h ht) hf
    (predictionComparison ht).admissible hq.symmetry hq.estimate hq.ward

/-- Sufficient estimates for the simultaneous conclusion. The lattice
and continuum readings use the original magnetic parameters throughout. -/
theorem ReferenceValue.constant_of_estimates (hv : ReferenceValue ν Δ B z D G)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hD : Calibrated ν Δ B z D) {ε C H : ℝ} (hε : 0 < ε)
    (hf : ∀ c, FiniteComparison ν Δ c ε C) (hs : ∀ c, TemplateStart ν Δ B z c ε H)
    (hm : ∀ c, MeterBound ν Δ c ε)
    (hl : LatticeCenterTail ν Δ B z D)
    (hang : Inversion.Angular (referenceKernel ν Δ B z D) Δ)
    (hq : WardFlux.HasBoundaryLimit (referenceKernel ν Δ B z D) K Δ)
    (hsmall : WardSmallInsertion Δ (magneticInsertion K Δ B))
    (hr : CellResponse ν z Q) :
    ∃ (B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) (T : Insertion) (D : Calibration)
      (l : Part → ℝ), IsLatticeStressTensor ν S z μ K Δ B G T D ∧
        HasConstantNormalization ν S z Δ B G T D l := by
  have hL := hv.canonical_lattice hν hS h ht hD hε hf hs hl hang hq hsmall
  obtain ⟨l, hu, _⟩ := hr.normalize hν hS h ht hL fun c => ⟨ε, C, hε, hf c, hm c⟩
  exact ⟨B, referenceKernel ν Δ B z D, magneticInsertion K Δ B, D, l, hL, hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
