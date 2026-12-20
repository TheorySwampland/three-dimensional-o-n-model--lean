module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Periodic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicPhase
import ONModel3D.StatisticalMechanics.PhaseDiagram.LowTemperature

/-! Select the stationary pure critical law from the phase classification
at the prescribed temperature. The same law carries monomial positivity
and all coordinate and diagonal reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {β : ℝ}

theorem positive_isotropic (hu : UniqueIsotropic N β) (hb : 0 ≤ β) :
    HasPositiveSpinMoments (isotropicState N β) := by
  have hv := hu.tendsto_torus (l := atTop) (p := dyadicProjection)
    (tendsto_const_nhds (x := β)) eventually_injOn_dyadic
  exact positive_of_tendsto hv (Eventually.of_forall fun _ => positive_torus N hb _)

theorem criticalState_of_isotropic (hu : UniqueIsotropic N (criticalBeta N))
    (hp : IsPureGibbsState (criticalBeta N) (isotropicState N (criticalBeta N))) :
    IsCriticalSpinState (isotropicState N (criticalBeta N)) ∧
    HasPositiveSpinMoments (isotropicState N (criticalBeta N)) ∧
    IsReflectionPositiveState (isotropicState N (criticalBeta N)).toMeasure := by
  obtain ⟨ht,hg,ho⟩ := isotropicState_spec N (criticalBeta N)
  have hb := criticalBeta_pos N
  refine ⟨⟨hb,ht,hg,hp,fun U => ?_⟩,positive_isotropic hu hb.le,
    reflectionPositive_of_isotropic hu hb.le hp⟩
  exact ⟨(rotateConfig U).measurable,congrArg ProbabilityMeasure.toMeasure (ho U)⟩

theorem criticalState_of_classification
    (hc : ∃ phase : MagnetizationSphere N (criticalBeta N) → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases (criticalBeta N) phase) :
    IsCriticalSpinState (isotropicState N (criticalBeta N)) ∧
    HasPositiveSpinMoments (isotropicState N (criticalBeta N)) ∧
    IsReflectionPositiveState (isotropicState N (criticalBeta N)).toMeasure := by
  obtain ⟨hu,hp⟩ := (critical_classification_iff_isotropic N).mp hc
  exact criticalState_of_isotropic hu hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
