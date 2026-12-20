module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Outside

/-! The factors of the tail pairing obey the original Gibbs equations
separately. The same construction works at every lattice displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem law_gibbs (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (v : Site) :
    PairGibbs β (law μ v) := by
  constructor
  · intro Λ F G
    change _ = ∫ p, updated β Λ F p.1 * G p.2 ∂(law μ v).toMeasure
    rw [law_product ht,law_product ht]
    apply integral_congr_ae
    filter_upwards [P_resample hg Λ F] with σ hσ
    rw [hσ]
  · intro Λ F G
    change _ = ∫ p, F p.1 * updated β Λ G p.2 ∂(law μ v).toMeasure
    rw [law_product ht,law_product ht]
    have hv : MeasurePreserving (shift v) μ.toMeasure μ.toMeasure := ht v
    apply integral_congr_ae
    filter_upwards [hv.quasiMeasurePreserving.tendsto_ae.eventually (P_resample hg Λ G)] with σ hσ
    rw [hσ]

theorem exists_pair (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (v : Site) :
    ∃ ρ : ProbabilityMeasure (Layer.Pair N), PairGibbs β ρ ∧ Layer.Stationary ρ ∧
      ∀ F G : C(SpinConfiguration N,ℝ), (∫ p, F p.1 * G p.2 ∂ρ.toMeasure) =
        ∫ σ, P μ F σ * P μ G (shift v σ) ∂μ.toMeasure :=
  ⟨law μ v,law_gibbs ht hg v,law_stationary ht v,law_product ht v⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
