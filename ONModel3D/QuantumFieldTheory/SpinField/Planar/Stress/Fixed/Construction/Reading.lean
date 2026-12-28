module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Zero.Nonzero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Result

/-!
# Simultaneous lattice and continuum readings before the Ward proof

Local data are compared in the bare unit. A nonzero translation
detector rules out a silent cubic sector. This determines the positive
normalization before any Ward identity is asserted for the limit.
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

variable {Q : Response.Microscopic}

theorem MagneticComparison.shear_positive (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) : 0 < shearValue K Δ :=
  ha.positive hν hS h (Gap.exists_not_zero hν hS h ht hq)

theorem TemplateBounds.limits (hd : TemplateBounds ν z Δ B D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hg : SeparatedStress ν z K Δ B D G) :
    IsStressInsertion G Δ B (magneticInsertion K Δ B) ∧
    HasLatticeLimits ν S z Δ B G (magneticInsertion K Δ B) D := by
  obtain ⟨_, _, _, hε, hf, _, hs⟩ := hd.estimates
  have hl := latticeCenterTail_of_twist hν hS h hd.calibrated hε hf hs ht
  have he := hl.continuum hν hS h hd.calibrated hg.magnetization
  have hi := he.insertion hν hS h hg.magnetization hg.conformal hg.splitting
  refine ⟨hi, fun a hₐ => ⟨hg.separated a hₐ, ?_⟩⟩
  exact contact_of_insertion hν hS h hg.magnetization hg.conformal hg.splitting hi
    hd.calibrated hg.separated he
    (fun b hb w hw _ => exterior_of_twist hν ht hd.calibrated hε hf hs b hb w hw) hl hₐ

/-- Full lattice readings at any pair of sufficiently large fixed radii.
The two measurements use a common magnetic field, kernel and mesh unit. -/
theorem MagneticComparison.readings (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ D, let B := shearValue K Δ
           let G := referenceKernel ν Δ B z D
           let T := magneticInsertion K Δ B
           D.base = base ∧ TemplateBounds ν z Δ B D ∧
             SeparatedStress ν z K Δ B D G ∧ Reads μ Δ B (K 4) (correlations G) ∧
             IsStressInsertion G Δ B T ∧ HasLatticeLimits ν S z Δ B G T D := by
  have hB := ha.shear_positive hν hS h ht hq
  obtain ⟨R, hR⟩ := ha.bounds hν hS h ht hB.ne'
  refine ⟨R, fun base hb => ?_⟩
  obtain ⟨D, he, hd⟩ := hR base hb
  have hg := hd.separated hν hS h ht hB.ne' (Shear.square_tendsto hν hS h)
    (Inversion.highModes hν hS h)
  exact ⟨D, he, hd, hg, hg.reads h, hd.limits hν hS h ht hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
