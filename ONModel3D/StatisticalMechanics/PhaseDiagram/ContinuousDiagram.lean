module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Three.Classification
public import ONModel3D.StatisticalMechanics.PhaseDiagram.VectorDiagram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarDiagram

/-! Phase classification and continuity for all N ≥ 2. Ordered temperatures above
the first onset still require the non-reentry statement in the last equivalence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem classifies_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β) :
    ClassifiesPhases β (maximalPhase (N := N) hβ) := by
  rcases hN.eq_or_lt with h | h
  · have hn : N = 2 := PNat.eq h.symm
    subst N
    exact (maximalPhase_classifies_iff 2 hβ).mpr
      ((classification_iff_length 2 hβ).mp (phase_diagram_two.2.2 β hβ).2.2)
  rcases (show 3 ≤ N.val from h).eq_or_lt with h3 | h4
  · exact Three.classifies h3.symm hβ
  · exact Quenched.classifies h4 hβ

theorem ergodic_length_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) :
    ‖magnetization μ‖ = spontaneousMagnetization N β :=
  (maximalPhase_classifies_iff N hβ).mp (classifies_of_two_le hN hβ) μ he

theorem ergodic_pure_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) : IsPureGibbsState β μ :=
  (maximal_phase hβ he.2.1 he.1 (ergodic_length_of_two_le hN hβ he)).1

theorem continuousOn_of_two_le (hN : 2 ≤ N.val) :
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) :=
  continuousOn_of_classification (fun _ hb => ⟨_,classifies_of_two_le hN hb⟩)

theorem closed_ergodic_of_two_le (hN : 2 ≤ N.val) :
    IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2} :=
  closed_ergodic_of_classification (fun _ hb => ⟨_,classifies_of_two_le hN hb⟩)

theorem uniqueIsotropic_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β) :
    UniqueIsotropic N β :=
  (classification_iff_unique_isotropic N hβ).mp ⟨_,classifies_of_two_le hN hβ⟩

theorem commonEnergy_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β) : CommonEnergy N β :=
  (uniqueIsotropic_of_two_le hN hβ).commonEnergy

theorem zero_at_critical_of_two_le (hN : 2 ≤ N.val) :
    spontaneousMagnetization N (criticalBeta N) = 0 :=
  (critical_classification_iff_zero N).mp ⟨_,classifies_of_two_le hN (criticalBeta_pos N)⟩

theorem zero_of_le_critical_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β) (hb : β ≤ criticalBeta N) :
    spontaneousMagnetization N β = 0 := by
  rcases hb.eq_or_lt with rfl | h
  · exact zero_at_critical_of_two_le hN
  · exact spontaneousMagnetization_zero_of_lt hβ h

theorem stationary_eq_of_le_critical_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β)
    (hb : β ≤ criticalBeta N) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    μ = isotropicState N β :=
  stationary_eq_isotropic_of_zero hβ (zero_of_le_critical_of_two_le hN hβ hb) ht hg

theorem critical_pure_of_two_le (hN : 2 ≤ N.val) :
    IsPureGibbsState (criticalBeta N) (isotropicState N (criticalBeta N)) :=
  (zeroPhase_all N _ (criticalBeta_pos N) (zero_at_critical_of_two_le hN)).2

theorem tendsto_periodic_of_two_le (hN : 2 ≤ N.val) (hβ : 0 < β)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
    {p : ∀ i, Site →+ T i}
    (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site)) :
    Tendsto (fun i => torusState N (t i) (p i)) l (𝓝 (isotropicState N β)) :=
  (uniqueIsotropic_of_two_le hN hβ).tendsto_torus ht hp

theorem phase_diagram_iff_no_reentry_of_two_le (hN : 2 ≤ N.val) :
    (0 < criticalBeta N ∧
      ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) ∧
      ∀ β : ℝ, 0 < β →
        spontaneousMagnetization N β ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < spontaneousMagnetization N β ↔ criticalBeta N < β) ∧
        ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
          ClassifiesPhases β phase) ↔
    (∀ γ δ : ℝ, 0 < γ → γ < δ → 0 < spontaneousMagnetization N γ →
      0 < spontaneousMagnetization N δ) := by
  rw [phase_diagram_iff_ordered_length]
  exact and_iff_right (fun _ hb _ _ he => ergodic_length_of_two_le hN hb he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
