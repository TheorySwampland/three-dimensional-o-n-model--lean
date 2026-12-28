module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Reading

/-!
# The two measured constants on one scaling limit

The radial coefficient is fixed before selecting either reference
radius. The microscopic and limiting responses use the same calibration.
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

theorem TemplateBounds.realization (hd : TemplateBounds ν z Δ B D)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) (hg : SeparatedStress ν z K Δ B D G)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hp : WardFlux.TranslationForm G K P) :
    IsLatticeStressTensor ν S z μ K Δ B G (magneticInsertion K Δ B) D ∧
      ∃ l, HasConstantNormalization ν S z Δ B G (magneticInsertion K Δ B) D l := by
  have hL := hd.lattice hν hS h ht hg hp
  obtain ⟨ε, C, _, hε, hf, hm, _⟩ := hd.estimates
  obtain ⟨l, hu, _⟩ := hq.normalize hν hS h ht hL (fun c => ⟨ε, C, hε, hf c, hm c⟩)
  exact ⟨hL, l, hu⟩

/-- Both cubic types can be measured on any sufficiently large fixed
stencils. The only remaining Ward input here is the action on the
lowest magnetic layer, up to an arbitrary real matrix. -/
theorem MagneticComparison.constants (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q)
    (hp : ∀ D G, SeparatedStress ν z K Δ (shearValue K Δ) D G →
      ∃ P, WardFlux.TranslationForm G K P) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ D l, let B := shearValue K Δ
             let G := referenceKernel ν Δ B z D
             let T := magneticInsertion K Δ B
             D.base = base ∧ IsLatticeStressTensor ν S z μ K Δ B G T D ∧
               HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨R, hR⟩ := ha.readings hν hS h ht hq
  refine ⟨R, fun base hb => ?_⟩
  obtain ⟨D, he, hd, hg, _⟩ := hR base hb
  obtain ⟨P, hP⟩ := hp _ _ hg
  obtain ⟨hL, l, hl⟩ := hd.realization hν hS h ht hq hg hP
  exact ⟨D, l, he, hL, hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
