module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.MixingLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CriticalState

/-! Selection at the prescribed threshold from strictly smaller
inverse temperatures. The zero-magnetization input is used below
the threshold, without any hypothesis on the magnetization at it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def IsLowerLimit (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ γ : ℕ → ℝ, StrictMono γ ∧ (∀ n, γ n < criticalBeta N) ∧
    Tendsto γ atTop (𝓝 (criticalBeta N)) ∧
    Tendsto (fun n => isotropicState N (γ n)) atTop (𝓝 ν)

theorem exists_lowerLimit (N : ℕ+) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration N), IsLowerLimit ν := by
  obtain ⟨γ,hγ,hl,hβ⟩ := exists_seq_strictMono_tendsto (criticalBeta N)
  obtain ⟨ν,φ,hφ,hν⟩ := CompactSpace.tendsto_subseq (fun n => isotropicState N (γ n))
  exact ⟨ν,γ ∘ φ,hγ.comp hφ,fun n => hl (φ n),hβ.comp hφ.tendsto_atTop,hν⟩

theorem IsLowerLimit.spec (h : IsLowerLimit ν) :
    IsTranslationInvariant ν ∧ IsGibbsState (criticalBeta N) ν ∧ IsIsotropic ν := by
  obtain ⟨γ,_,_,hβ,hν⟩ := h
  exact ⟨(isClosed_translationInvariant N).mem_of_tendsto hν
      (Eventually.of_forall fun n => (isotropicState_spec N (γ n)).1),
    gibbs_of_tendsto hβ hν (Eventually.of_forall fun n => (isotropicState_spec N (γ n)).2.1),
    (isClosed_isotropic N).mem_of_tendsto hν
      (Eventually.of_forall fun n => (isotropicState_spec N (γ n)).2.2)⟩

/-- Only the invariant sector and purity of its selected representative
are needed at positive inverse temperatures of zero magnetization. -/
def ZeroPhase (N : ℕ+) : Prop :=
  ∀ β : ℝ, 0 < β → spontaneousMagnetization N β = 0 →
    UniqueIsotropic N β ∧ IsPureGibbsState β (isotropicState N β)

theorem ZeroPhase.below (hz : ZeroPhase N) {β : ℝ} (hb : 0 < β)
    (hl : β < criticalBeta N) :
    UniqueIsotropic N β ∧ IsPureGibbsState β (isotropicState N β) :=
  hz β hb (spontaneousMagnetization_zero_of_lt hb hl)

theorem IsLowerLimit.approximation (h : IsLowerLimit ν) (hz : ZeroPhase N) :
    ∃ u : ℕ → ProbabilityMeasure (SpinConfiguration N), Tendsto u atTop (𝓝 ν) ∧
      ∀ᶠ k in atTop, IsReflectionPositiveState (u k).toMeasure := by
  obtain ⟨γ,_,hl,hβ,hν⟩ := h
  refine ⟨_,hν,?_⟩
  filter_upwards [hβ.eventually (lt_mem_nhds (criticalBeta_pos N))] with k hk
  obtain ⟨hu,hp⟩ := hz.below hk (hl k)
  exact reflectionPositive_of_isotropic hu hk.le hp

theorem IsLowerLimit.reflected (h : IsLowerLimit ν) (hz : ZeroPhase N) :
    IsReflectionPositiveState ν.toMeasure := by
  obtain ⟨_,hu,hp⟩ := h.approximation hz
  exact reflectionPositiveState_of_tendsto hu hp

theorem IsLowerLimit.ae_constant (h : IsLowerLimit ν) (hz : ZeroPhase N)
    {a : Site} (ha : a ≠ 0) {X : SpinConfiguration N → ℝ} (hX : MemLp X 2 ν.toMeasure)
    (hinv : X ∘ shift a =ᵐ[ν.toMeasure] X) :
    ∀ᵐ σ ∂ν.toMeasure, X σ = ∫ τ, X τ ∂ν.toMeasure := by
  obtain ⟨_,hu,hp⟩ := h.approximation hz
  exact ae_constant_of_reflected_limit hu hp ha hX hinv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
