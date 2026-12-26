module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Prior
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Marginal
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Entropy

/-! The entropy chain rule for the Gaussian replica experiment in skew.md (1).
Only additional replicas pay the posterior normalization correction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Set Transport Replica Heat
open Real (log)

variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : ℝ} {d : ι → ℝ} {m : (ι → ℝ) → ℝ}
  {ρ μ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

/-- The exact correction from the additional observed marginals. -/
theorem chain (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ) (b : κ → Bool) (hσ : 0 < σ) :
    let P := law ρ b σ
    let Q := law μ b σ
    P ≪ Q ∧ Integrable (llr P Q) P ∧
      (∫ u, llr P Q u ∂P) =
        (Fintype.card (Option κ) : ℝ) * (∫ x, llr ρ μ x ∂ρ) - correction ρ μ b σ := by
  have := probability_law μ b hσ
  exact integral_of_marginals h hi hσ (law_eq_weighted h b hσ) (map_replica ρ b hσ)
    (map_reading ρ b hσ)

/-- Information-theoretic form, with the exact number of replicas. -/
theorem klDiv_le (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ) (b : κ → Bool) (hσ : 0 < σ) :
    InformationTheory.klDiv (law ρ b σ) (law μ b σ) ≤
      Fintype.card (Option κ) * InformationTheory.klDiv ρ μ := by
  have hp := probability_law ρ b hσ
  have hq := probability_law μ b hσ
  obtain ⟨hac, hint, he⟩ := chain h hi b hσ
  exact klDiv_of_integral h hi hσ hac hint he

/-- The form used by the change-of-variables estimate with a positive reference
density on the box. -/
theorem entropy (hm : HasDensity (Icc 0 d) m μ) (hρ : ρ ≪ volume)
    (hK : ∀ᵐ x ∂ρ, x ∈ Icc 0 d)
    (hi : Integrable (fun x => log (volumeDensity ρ x / m x)) ρ)
    (b : κ → Bool) (hσ : 0 < σ) :
    let P := law ρ b σ
    let Q := law μ b σ
    P ≪ Q ∧ Integrable (llr P Q) P ∧
      (∫ u, llr P Q u ∂P) ≤
        (Fintype.card (Option κ) : ℝ) * ∫ x, log (volumeDensity ρ x / m x) ∂ρ := by
  have h := ac_of_density hm measurableSet_Icc hρ hK
  have he := llr_eq_log_ratio hm isCompact_Icc h
  have hllr := hi.congr he.symm
  obtain ⟨hp, hq, e⟩ := chain h hllr b hσ
  refine ⟨hp, hq, ?_⟩
  rw [e, ← integral_congr_ae he]
  exact sub_le_self _ (correction_nonneg h hllr b hσ)

variable [DecidableEq ι] {p q : (ι → ℝ) → ℝ} {c : ℝ → ℝ} {s : ℝ}
  {ν ξ : Measure (ι → ℝ)} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
  {π : Measure ((ι → ℝ) × (ι → ℝ))}

/-- The comparison for an interpolated optimal law directly in terms of the
endpoint log densities. -/
theorem interpolation (hr : Regular (Icc 0 d) c π)
    (hp : HasDensity (Icc 0 d) p ν) (hq : HasDensity (Icc 0 d) q ξ) (hc : Smooth c)
    (ho : IsOptimal ν ξ (cost c) π) (hs : s ∈ Icc 0 1) (hm : HasDensity (Icc 0 d) m μ)
    (b : κ → Bool) (hσ : 0 < σ) :
    let P := law (π.map (point s)) b σ
    let Q := law μ b σ
    P ≪ Q ∧ Integrable (llr P Q) P ∧
      (∫ u, llr P Q u ∂P) ≤ (Fintype.card (Option κ) : ℝ) *
        ∫ z, (1 - s) * log (p z.1) + s * log (q z.2) - log (m (point s z)) ∂π := by
  have := ho.toIsPlan.probability
  obtain ⟨hi, he⟩ := hr.entropy_le hp hq hc ho hs hm.continuousOn hm.pos
  obtain ⟨ha, hb, hu⟩ := entropy hm (hr.segment hp hq hc ho hs).1
    (ho.toIsPlan.ae_point_mem hp hq hs) hi b hσ
  exact ⟨ha, hb, hu.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
