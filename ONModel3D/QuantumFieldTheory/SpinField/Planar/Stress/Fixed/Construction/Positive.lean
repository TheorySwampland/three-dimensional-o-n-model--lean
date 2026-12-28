module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Zero.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Silent

/-!
# Strict positivity from a nonvanishing local observable

If the shear infimum vanished, every magnetic probe would be zero.
Visibility gives a subsequence with those values along every
vanishing mesh sequence. Cubic closure then kills the full prediction.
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

theorem MagneticComparison.zeroAt (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : shearValue K Δ = 0) (c : Part) : Gap.ZeroAt c 3 := by
  obtain ⟨p, hp, hv⟩ := ha.visible c
  intro n hn Z hZ
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, a, hP⟩ := hv (n ∘ φ) (hn.comp hφ) (Z.along hφ) ((hZ.along hφ).mono hp.le)
  have hj := hψ.tendsto_atTop
  have h0 : ((Z.along hφ).along hj).Presents ν z (Gap.bareProbe K Δ) 0 := by
    refine hP.change (b := 0) (H := Gap.bareProbe K Δ) ?_
    intro m l y hy
    rw [Gap.bareProbe, Gap.magneticProbe_vanishes hν hS h hb c l hy, mul_zero, zero_mul]
  have hψ' := (hn.comp hφ).comp hj
  have hg := ha.closed c _ hψ' _ ((hZ.along hφ).along hj) (h0.invisible hν hS h hψ')
  exact ⟨ψ, hg⟩

theorem MagneticComparison.positive (ha : MagneticComparison ν z K Δ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hn : ∃ c, ¬ Gap.ZeroAt c 3) : 0 < shearValue K Δ := by
  obtain ⟨c, hc⟩ := hn
  exact lt_of_le_of_ne (shearValue_nonneg hν hS h)
    fun he => hc (ha.zeroAt hν hS h he.symm c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
