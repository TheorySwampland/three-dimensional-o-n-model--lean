module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarDiagram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Maximal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.IsotropicPhase
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ZeroPhase

/-! The zero-magnetization part of the phase diagram in every
dimension of the spin. Uniqueness is among stationary Gibbs states.
Purity is with respect to the entire Gibbs simplex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem zeroPhase_all (N : ℕ+) : Critical.ZeroPhase N := by
  by_cases h₁ : N.val = 1
  · have he : N = 1 := PNat.eq h₁
    subst N
    intro β hβ hz
    have hc := classify_of_unique (unique_gibbs_one_of_zero hβ.le hz)
    exact ⟨uniqueIsotropic_of_classification hc,pure_isotropic_of_classification_zero hz hc⟩
  by_cases h₂ : N.val = 2
  · have he : N = 2 := PNat.eq h₂
    subst N
    intro β hβ hz
    exact ⟨uniqueIsotropic_two hβ,
      pure_isotropic_of_classification_zero hz (phase_diagram_two.2.2 β hβ).2.2⟩
  have hn : 1 ≤ N.val := N.property
  exact Critical.zeroPhase_of_three (by omega)

theorem classify_of_zero_magnetization (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    ClassifiesPhases β (fun _ : MagnetizationSphere N β => isotropicState N β) := by
  obtain ⟨hu,hp⟩ := zeroPhase_all N β hβ hz
  exact hu.classification_of_pure hp

theorem classify_of_lt_criticalBeta (hβ : 0 < β) (hlt : β < criticalBeta N) :
    ClassifiesPhases β (fun _ : MagnetizationSphere N β => isotropicState N β) :=
  classify_of_zero_magnetization hβ (spontaneousMagnetization_zero_of_lt hβ hlt)

theorem stationary_unique_iff_zero (hβ : 0 < β) :
    {ν : ProbabilityMeasure (SpinConfiguration N) |
      IsTranslationInvariant ν ∧ IsGibbsState β ν}.Subsingleton ↔
      spontaneousMagnetization N β = 0 := by
  refine ⟨spontaneousMagnetization_zero_of_stationary_unique,fun hz => ?_⟩
  obtain ⟨hu,hp⟩ := zeroPhase_all N β hβ hz
  exact hu.stationary_unique_of_pure hp

theorem stationary_eq_isotropic_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    μ = isotropicState N β :=
  (stationary_unique_iff_zero hβ).mpr hz ⟨ht,hg⟩
    ⟨(isotropicState_spec N β).1,(isotropicState_spec N β).2.1⟩

theorem stationary_pure_of_zero (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    IsPureGibbsState β μ := by
  rw [stationary_eq_isotropic_of_zero hβ hz ht hg]
  exact (zeroPhase_all N β hβ hz).2

theorem critical_classification_iff_zero (N : ℕ+) :
    (∃ phase : MagnetizationSphere N (criticalBeta N) → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases (criticalBeta N) phase) ↔
    spontaneousMagnetization N (criticalBeta N) = 0 :=
  ⟨fun h => (uniqueIsotropic_of_classification h).zero_at_critical,
    fun hz => ⟨_,classify_of_zero_magnetization (criticalBeta_pos N) hz⟩⟩

theorem critical_classification_iff_continuousAt (N : ℕ+) :
    (∃ phase : MagnetizationSphere N (criticalBeta N) → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases (criticalBeta N) phase) ↔
    ContinuousAt (spontaneousMagnetization N) (criticalBeta N) :=
  (critical_classification_iff_zero N).trans
    ⟨continuousAt_of_spontaneousMagnetization_zero,zero_at_critical_of_continuous (criticalBeta_pos N)⟩

/-- Both remaining inputs concern positive magnetization. The second
one does not follow here from the classification at a single temperature. -/
theorem phase_diagram_iff_ordered (N : ℕ+) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∀ β : ℝ, 0 < β → 0 < spontaneousMagnetization N β →
      ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
        ClassifiesPhases β phase) ∧
    (∀ γ δ : ℝ, 0 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) := by
  constructor
  · intro h
    refine ⟨fun β hb _ => (h.2.2 β hb).2.2,fun γ δ hγ hgd hm => ?_⟩
    exact (h.2.2 δ (hγ.trans hgd)).2.1.mpr (((h.2.2 γ hγ).2.1.mp hm).trans hgd)
  rintro ⟨hc,hu⟩
  apply (phase_diagram_iff_remaining N).mpr
  refine ⟨fun β hb => ?_,fun γ δ hγ => hu γ δ (lt_trans (by norm_num) hγ)⟩
  have hβ : 0 < β := lt_trans (by norm_num) hb
  rcases (spontaneousMagnetization_mem_Icc N β).1.eq_or_lt with hz | hm
  · exact ⟨_,classify_of_zero_magnetization hβ hz.symm⟩
  · exact hc β hβ hm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
