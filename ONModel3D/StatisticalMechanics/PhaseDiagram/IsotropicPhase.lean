module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PhaseReduction

/-! The invariant sector suffices for continuity. At criticality, phase
classification asks in addition for purity of the invariant state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem UniqueIsotropic.continuousAt_magnetization (hu : UniqueIsotropic N β) (hβ : 0 < β) :
    ContinuousAt (spontaneousMagnetization N) β :=
  continuousAt_of_maximal_length hβ fun _ he => hu.length he

theorem UniqueIsotropic.zero_at_critical (hu : UniqueIsotropic N (criticalBeta N)) :
    spontaneousMagnetization N (criticalBeta N) = 0 :=
  zero_at_critical_of_length fun _ he => hu.length he

theorem UniqueIsotropic.stationary_unique_of_pure (hu : UniqueIsotropic N β)
    (hp : IsPureGibbsState β (isotropicState N β)) :
    {μ : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant μ ∧ IsGibbsState β μ}.Subsingleton := by
  apply Set.subsingleton_of_forall_eq (isotropicState N β)
  rintro μ ⟨ht,hg⟩
  exact eq_of_pure_average hg hp (hu.average_eq ht hg)

theorem UniqueIsotropic.classification_of_pure (hu : UniqueIsotropic N β)
    (hp : IsPureGibbsState β (isotropicState N β)) :
    ClassifiesPhases β (fun _ : MagnetizationSphere N β => isotropicState N β) :=
  classify_of_unique_stationary_pure (isotropicState_spec N β).1 (isotropicState_spec N β).2.1
    hp (hu.stationary_unique_of_pure hp)

theorem pure_isotropic_of_classification_zero (hz : spontaneousMagnetization N β = 0)
    (hc : ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) :
    IsPureGibbsState β (isotropicState N β) := by
  obtain ⟨_,_,hp⟩ := (classification_iff N β).mp hc
  obtain ⟨phase,hphase⟩ := hc
  have hu := stationary_unique_of_classify_zero hz hphase
  exact hp _ (ergodic_unique_of_stationary_unique hu
    (isotropicState_spec N β).1 (isotropicState_spec N β).2.1)

theorem critical_classification_iff_isotropic (N : ℕ+) :
    (∃ phase : MagnetizationSphere N (criticalBeta N) → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases (criticalBeta N) phase) ↔
    UniqueIsotropic N (criticalBeta N) ∧
      IsPureGibbsState (criticalBeta N) (isotropicState N (criticalBeta N)) := by
  constructor
  · intro hc
    have hu := uniqueIsotropic_of_classification hc
    exact ⟨hu,pure_isotropic_of_classification_zero hu.zero_at_critical hc⟩
  · rintro ⟨hu,hp⟩
    exact ⟨_,hu.classification_of_pure hp⟩

theorem phase_diagram_iff_isotropic (N : ℕ+) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∀ β : ℝ, 1/1000 < β →
      UniqueIsotropic N β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration N),
        IsTranslationInvariant ν ∧ StabilizerInvariant ν ∧ IsPureGibbsState β ν) ∧
    (∀ γ δ : ℝ, 1/1000 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) := by
  rw [phase_diagram_iff_remaining]
  exact and_congr_left' (forall_congr' fun b => forall_congr' fun _ =>
    classification_iff_isotropic N b)


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
