module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Continuum.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Insertion

/-!
# A common continuum kernel for all large fixed radii

The threshold is chosen before either lattice radius or any
representative of the stress tensor. The same calibration works for
all continuum representatives at the given magnetic scaling limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B B' : ℝ}
    {G G' : ScalarStressKernel 2 (Fin 2)} {T T' : Insertion} {D : Calibration} {l : Part → ℝ}

variable {Q : Response.Microscopic}

/-- Uniformity in the choice of continuum representative includes
the contact limits for both the measured and constant factors. -/
theorem MagneticComparison.realizations (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) :
    ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
      ∃ (D : Calibration) (l : Part → ℝ), D.base = base ∧
        ∀ B G T, IsConformalStressTensor μ K Δ B G T →
          IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l := by
  obtain ⟨R, hR⟩ := ha.fixed_radii hν hS h ht hq
  refine ⟨R, fun base hb => ?_⟩
  obtain ⟨D, l, he, hL, hC⟩ := hR base hb
  exact ⟨D, l, he, fun _ _ _ hG => hL.realizes_constant hC h hG⟩

/-- All sufficiently large lattice templates converge to one kernel,
chosen solely from the magnetic data and independent of both radii. -/
theorem MagneticComparison.common (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hq : CellResponse ν z Q) :
    let B := shearValue K Δ
    let G := Multiple.kernel ν z Δ B
    let T := magneticInsertion K Δ B
    IsConformalStressTensor μ K Δ B G T ∧
      ∃ R₀ : ℕ+, ∀ base : Part → ℕ+, (∀ c, R₀ ≤ base c) →
        ∃ (D : Calibration) (l : Part → ℝ), D.base = base ∧
          IsLatticeStressTensor ν S z μ K Δ B G T D ∧
            HasConstantNormalization ν S z Δ B G T D l := by
  have hb := ha.shear_positive hν hS h ht hq
  have hG := tensor_of_shear_limit hν hS h ht hb.ne' (Shear.square_tendsto hν hS h)
  obtain ⟨R, hR⟩ := ha.realizations hν hS h ht hq
  refine ⟨hG, R, fun base hbase => ?_⟩
  obtain ⟨D, l, he, hd⟩ := hR base hbase
  exact ⟨D, l, he, hd _ _ _ hG⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
