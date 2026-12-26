module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Expectation
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Relative entropy for replicas, with the exact subtraction coming from all
posterior normalizers. The original and reference experiments use the same noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory InformationTheory Replica Linear Heat

variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : ℝ} {b : κ → Bool}
  {ρ μ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

theorem integral_of_marginals [IsProbabilityMeasure (law μ b σ)]
    (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ) (hσ : 0 < σ)
    (he : law ρ b σ = (law μ b σ).withDensity (ratio ρ μ b σ))
    (hm : ∀ a : Option κ, (law ρ b σ).map (fun u => replica u.1 a) = ρ)
    (hn : ∀ a : Option κ, (law ρ b σ).map (fun u => reading b u.2 a) = observed ρ id (scale b σ a)) :
    let P := law ρ b σ
    let Q := law μ b σ
    P ≪ Q ∧ Integrable (llr P Q) P ∧
      (∫ u, llr P Q u ∂P) =
        (Fintype.card (Option κ) : ℝ) * (∫ x, llr ρ μ x ∂ρ) - correction ρ μ b σ := by
  obtain ⟨hac, hlog⟩ := law_llr h hσ he hm
  obtain ⟨hint, hvalue⟩ := logRatio_integral h hi hσ hm hn
  exact ⟨hac, hint.congr hlog.symm, (integral_congr_ae hlog).trans hvalue⟩

theorem klDiv_of_integral [IsProbabilityMeasure (law ρ b σ)] [IsProbabilityMeasure (law μ b σ)]
    (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ) (hσ : 0 < σ)
    (hac : law ρ b σ ≪ law μ b σ)
    (hint : Integrable (llr (law ρ b σ) (law μ b σ)) (law ρ b σ))
    (he : (∫ u, llr (law ρ b σ) (law μ b σ) u ∂law ρ b σ) =
      (Fintype.card (Option κ) : ℝ) * (∫ x, llr ρ μ x ∂ρ) - correction ρ μ b σ) :
    klDiv (law ρ b σ) (law μ b σ) ≤ Fintype.card (Option κ) * klDiv ρ μ := by
  rw [klDiv_of_ac_of_integrable hac hint, klDiv_of_ac_of_integrable h hi, he]
  simp only [probReal_univ, add_sub_cancel_right]
  refine (ENNReal.ofReal_le_ofReal (sub_le_self _ (correction_nonneg h hi b hσ))).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
