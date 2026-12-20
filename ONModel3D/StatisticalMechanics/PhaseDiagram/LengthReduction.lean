module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.MaximalPhase

/-! It remains to identify the lengths of the ergodic magnetizations.
The continuous family, purity and uniqueness on the sphere have already
been proved at each positive inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ}

theorem maximalPhase_ergodic (hβ : 0 < β) (v : MagnetizationSphere N β) :
    IsErgodicGibbsState β (maximalPhase hβ v) :=
  ergodic_of_pure (maximalPhase_spec hβ v).1 (maximalPhase_pure hβ v)

theorem maximalPhase_eq (hβ : 0 < β) (v : MagnetizationSphere N β)
    {μ : ProbabilityMeasure (SpinConfiguration N)} (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hm : magnetization μ = v.val) : maximalPhase hβ v = μ :=
  (unique_stationary_at_maximum hβ v).unique (maximalPhase_spec hβ v) ⟨ht,hg,hm⟩

theorem maximalPhase_classifies_iff (N : ℕ+) (hβ : 0 < β) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) ↔
    ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      ‖magnetization μ‖ = spontaneousMagnetization N β := by
  refine ⟨fun hc => ((classification_iff N β).mp ⟨_,hc⟩).1,fun hl => ?_⟩
  refine classify_of_continuous_family (continuous_maximalPhase N hβ)
    (fun v => (maximalPhase_spec hβ v).2.2) (maximalPhase_pure hβ) ?_
  intro μ
  constructor
  · intro hμ
    let v : MagnetizationSphere N β :=
      ⟨magnetization μ,by rw [Metric.mem_sphere,dist_zero_right,hl μ hμ]⟩
    exact ⟨v,maximalPhase_eq hβ v hμ.2.1 hμ.1 rfl⟩
  · rintro ⟨v,rfl⟩
    exact maximalPhase_ergodic hβ v

theorem classification_iff_length (N : ℕ+) (hβ : 0 < β) :
    (∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) ↔
    ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      ‖magnetization μ‖ = spontaneousMagnetization N β :=
  ⟨fun hc => ((classification_iff N β).mp hc).1,
    fun hl => ⟨_,(maximalPhase_classifies_iff N hβ).mpr hl⟩⟩

theorem classification_iff_unique_isotropic (N : ℕ+) (hβ : 0 < β) :
    (∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) ↔ UniqueIsotropic N β := by
  obtain ⟨μ,ht,hg,hm⟩ := exists_maximizer N β
  have hp := (maximal_phase hβ ht hg hm).1
  exact classification_iff_unique_isotropic_of_pure (ergodic_of_pure ht hp) hp
    (stabilizer_of_maximal hβ ht hg hm)

theorem phase_diagram_iff_ordered_length (N : ℕ+) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∀ β : ℝ, 0 < β → 0 < spontaneousMagnetization N β →
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
        ‖magnetization μ‖ = spontaneousMagnetization N β) ∧
    (∀ γ δ : ℝ, 0 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) := by
  rw [phase_diagram_iff_ordered]
  exact and_congr_left' (forall_congr' fun _ => forall_congr' fun hb =>
    forall_congr' fun _ => classification_iff_length N hb)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
