module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MaximalLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.VectorDiagram

/-! For N ≥ 4 every ergodic Gibbs law at positive inverse temperature
is a maximal phase and has a Gaussian scaling limit. No monotonicity of
the ordered region is used. See continuity/sphere.md and ergodic.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {e : Spin N} (hN : 4 ≤ N.val) (hβ : 0 < β) (he : IsErgodicGibbsState β ν)

include hN hβ he

theorem reflectionPositive_of_four_le : IsReflectionPositiveState ν.toMeasure :=
  reflectionPositive_of_maximal hβ he.2.1 he.1 (ergodic_length_of_four_le hN hβ he)

theorem exists_gaussian_limit_of_four_le :
    ∃ (A : LinearMap.BilinForm ℝ (SpinSpace N)) (μ : FieldLaw N),
      CommonAmplitude ν A ∧ IsNewtonField A μ ∧
      HasFieldLimit atTop (fun r => ν.map (fluctuation (magnetization ν) r)) μ :=
  exists_gaussian_limit_of_maximal hβ he.2.1 he.1 (ergodic_length_of_four_le hN hβ he)

theorem exists_axialAmplitude_of_four_le (hmag : magnetization ν = m • e.val) :
    ∃ α ℓ : ℝ, β * α ∈ Set.Icc (m^2) 1 ∧ β * ℓ ∈ Set.Icc 0 1 ∧ AxialAmplitude ν e α ℓ :=
  exists_axialAmplitude_of_maximal hβ he.2.1 he.1 (ergodic_length_of_four_le hN hβ he)
    (by omega) hmag

theorem goldstone_iff_longitudinal_of_four_le (hp : 0 < m)
    (hmag : magnetization ν = m • e.val) :
    (∃ (a : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < a ∧ m^2 ≤ β*a ∧ β*a ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e a μ) ↔
      LongitudinalZero ν e :=
  goldstone_iff_longitudinal_of_maximal hβ he.2.1 he.1 (ergodic_length_of_four_le hN hβ he)
    (by omega) hp hmag

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
