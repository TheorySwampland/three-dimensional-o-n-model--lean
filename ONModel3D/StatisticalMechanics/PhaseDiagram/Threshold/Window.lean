module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Sliding

/-! The signed-window inputs and comparison of susceptibility scales at
zero spontaneous magnetization, continuity/boundary.md, lines 17–35,
and continuity/endpoint.md, lines 12–26. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem signed_input (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    IsReflectionPositiveState μ.toMeasure ∧ Critical.IsSpinSymmetric μ ∧
      Critical.HasPositiveSpinMoments μ := by
  rw [stationary_eq_isotropic_of_zero hb hm ht hg]
  obtain ⟨hu,hp⟩ := zeroPhase_all N β hb hm
  exact ⟨Critical.reflectionPositive_of_isotropic hu hb.le hp,
    Critical.spinSymmetric_of_isotropic (isotropicState_spec N β).2.2,
    Critical.positive_isotropic hu hb.le⟩

theorem window_bound (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    {n m : ℕ} (hn : 0 < n) (hnm : n ≤ m) :
    Critical.susceptibility μ m / (m:ℝ)^2 ≤
      Critical.slidingConstant * (Critical.susceptibility μ n / (n:ℝ)^2) := by
  obtain ⟨hr,hs,hp⟩ := signed_input hb hm ht hg
  exact Critical.sliding_of_reflection hr hs hp.twoPoint_nonneg hn hnm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
