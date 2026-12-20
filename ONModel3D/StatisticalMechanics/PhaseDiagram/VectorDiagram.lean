module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Formula
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PhaseReduction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroMagnetization
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.MeanEnergy

/-! Stationary phases for four or more spin components, continuity/sphere.md,
lines 5–13. The phase classification and continuity do not require
that order persist at larger inverse temperatures. The final equivalence
isolates exactly this remaining assertion in the phase diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem ergodic_length_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) :
    ‖magnetization μ‖ = spontaneousMagnetization N β :=
  (maximalPhase_classifies_iff N hβ).mp (Quenched.classifies hN hβ) μ he

theorem ergodic_pure_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β)
    (he : IsErgodicGibbsState β μ) : IsPureGibbsState β μ :=
  (maximal_phase hβ he.2.1 he.1 (ergodic_length_of_four_le hN hβ he)).1

theorem continuousOn_of_four_le (hN : 4 ≤ N.val) :
    ContinuousOn (spontaneousMagnetization N) (Set.Ioi 0) :=
  continuousOn_of_classification (fun _ hb => ⟨_,Quenched.classifies hN hb⟩)

theorem closed_ergodic_of_four_le (hN : 4 ≤ N.val) :
    IsClosed {p : ↥(Set.Ioi (0 : ℝ)) × ProbabilityMeasure (SpinConfiguration N) |
      IsErgodicGibbsState p.1.val p.2} :=
  closed_ergodic_of_classification (fun _ hb => ⟨_,Quenched.classifies hN hb⟩)

theorem uniqueIsotropic_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β) :
    UniqueIsotropic N β :=
  (classification_iff_unique_isotropic N hβ).mp ⟨_,Quenched.classifies hN hβ⟩

theorem commonEnergy_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β) : CommonEnergy N β :=
  (uniqueIsotropic_of_four_le hN hβ).commonEnergy

theorem zero_at_critical_of_four_le (hN : 4 ≤ N.val) :
    spontaneousMagnetization N (criticalBeta N) = 0 :=
  (critical_classification_iff_zero N).mp ⟨_,Quenched.classifies hN (criticalBeta_pos N)⟩

theorem zero_of_le_critical_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β) (hb : β ≤ criticalBeta N) :
    spontaneousMagnetization N β = 0 := by
  rcases hb.eq_or_lt with rfl | h
  · exact zero_at_critical_of_four_le hN
  · exact spontaneousMagnetization_zero_of_lt hβ h

theorem stationary_eq_of_le_critical_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β)
    (hb : β ≤ criticalBeta N) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    μ = isotropicState N β :=
  stationary_eq_isotropic_of_zero hβ (zero_of_le_critical_of_four_le hN hβ hb) ht hg

theorem critical_pure_of_four_le (hN : 4 ≤ N.val) :
    IsPureGibbsState (criticalBeta N) (isotropicState N (criticalBeta N)) :=
  (zeroPhase_all N _ (criticalBeta_pos N) (zero_at_critical_of_four_le hN)).2

theorem tendsto_periodic_of_four_le (hN : 4 ≤ N.val) (hβ : 0 < β)
    {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Fintype (T i)]
    {p : ∀ i, Site →+ T i}
    (ht : Tendsto t l (𝓝 β))
    (hp : ∀ S : Finset Site, ∀ᶠ i in l, Set.InjOn (p i) (S : Set Site)) :
    Tendsto (fun i => torusState N (t i) (p i)) l (𝓝 (isotropicState N β)) :=
  (uniqueIsotropic_of_four_le hN hβ).tendsto_torus ht hp

theorem phase_diagram_iff_no_reentry_of_four_le (hN : 4 ≤ N.val) :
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
  exact and_iff_right (fun _ hb _ _ he => ergodic_length_of_four_le hN hb he)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
