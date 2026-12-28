module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Unique

/-!
# Transfer of a lattice realization to any representative

Only the values on compact windows enter the smeared lattice
limit. A realization therefore works for every continuum tensor
on the given magnetic data, with its original calibration and
the very same pair of limiting factors.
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

theorem HasLatticeLimits.replace_tensor (hl : HasLatticeLimits ν S z Δ B G T D)
    (hG : IsConformalStressTensor μ K Δ B G T)
    (hG' : IsConformalStressTensor μ K Δ B' G' T') :
    HasLatticeLimits ν S z Δ B' G' T' D := by
  obtain ⟨he, hk, hi⟩ := hG.unique_data hG'
  subst B'
  intro a ha
  obtain ⟨hs, hc⟩ := hl.congr_kernel hk a ha
  refine ⟨hs, ?_⟩
  intro w hw n f hf A hA
  rw [← hi n f hf A hA]
  exact hc w hw n f hf A hA

theorem IsLatticeStressTensor.realizes (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG' : IsConformalStressTensor μ K Δ B' G' T') :
    IsLatticeStressTensor ν S z μ K Δ B' G' T' D := by
  have he := tendsto_nhds_unique hL.continuum.shear hG'.shear
  subst B'
  exact lattice_of_limits h hG' hL.calibrated (hL.limits.replace_tensor hL.continuum hG')

theorem IsLatticeStressTensor.realizes_constant
    (hL : IsLatticeStressTensor ν S z μ K Δ B G T D)
    (hC : HasConstantNormalization ν S z Δ B G T D l)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG' : IsConformalStressTensor μ K Δ B' G' T') :
    IsLatticeStressTensor ν S z μ K Δ B' G' T' D ∧
      HasConstantNormalization ν S z Δ B' G' T' D l :=
  ⟨hL.realizes h hG', hC.positive, hC.convergence, hC.limits.replace_tensor hL.continuum hG'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
