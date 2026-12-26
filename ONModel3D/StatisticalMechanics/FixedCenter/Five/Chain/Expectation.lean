module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Joint

/-! Under the current experiment all replicas have the current law. Each
normalizer is averaged against the corresponding Gaussian observation law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open MeasureTheory Replica Linear Heat

section Marginal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure X} {Q : Measure Y} {f : X → Y} {g : Y → ℝ}

private theorem marginal (hf : Measurable f) (h : P.map f = Q) (hg : Integrable g Q) :
    Integrable (fun x => g (f x)) P ∧ (∫ x, g (f x) ∂P) = ∫ y, g y ∂Q := by
  rw [← h] at hg ⊢
  exact ⟨hg.comp_measurable hf, (integral_map hf.aemeasurable hg.aestronglyMeasurable).symm⟩

end Marginal

variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : ℝ} {b : κ → Bool}
  {ρ μ : Measure (ι → ℝ)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]

/-- Explicit integral of the correction from the additional observations. -/
def correction (ρ μ : Measure (ι → ℝ)) (b : κ → Bool) (σ : ℝ) : ℝ :=
  ∑ k, ∫ z, readingRatio ρ μ (scale b σ (some k)) z ∂observed ρ id (scale b σ (some k))

theorem correction_nonneg (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ) (b : κ → Bool)
    (hσ : 0 < σ) : 0 ≤ correction ρ μ b σ :=
  Finset.sum_nonneg fun k _ => (observation h hi (scale_pos b hσ (some k))).2

theorem logRatio_integral (h : ρ ≪ μ) (hi : Integrable (llr ρ μ) ρ) (hσ : 0 < σ)
    (hm : ∀ a : Option κ, (law ρ b σ).map (fun u => replica u.1 a) = ρ)
    (hn : ∀ a : Option κ, (law ρ b σ).map (fun u => reading b u.2 a) = observed ρ id (scale b σ a)) :
    Integrable (logRatio ρ μ b σ) (law ρ b σ) ∧
      (∫ u, logRatio ρ μ b σ u ∂law ρ b σ) =
        (Fintype.card (Option κ) : ℝ) * (∫ x, llr ρ μ x ∂ρ) - correction ρ μ b σ := by
  have hr (a : Option κ) := marginal
    (show Measurable (fun u : Sample κ ι => replica u.1 a) from
      (measurable_replica a).comp measurable_fst) (hm a) hi
  have ho (k : κ) := marginal
    (show Measurable (fun u : Sample κ ι => reading b u.2 (some k)) from
      (continuous_reading b (some k)).measurable.comp measurable_snd)
    (hn (some k)) (observation h hi (scale_pos b hσ (some k))).1
  have hx := integrable_finsetSum Finset.univ fun i _ => (hr i).1
  have hy := integrable_finsetSum Finset.univ fun i _ => (ho i).1
  refine ⟨hx.sub hy, ?_⟩
  unfold logRatio correction
  rw [integral_sub hx hy, integral_finsetSum _ (fun i _ => (hr i).1),
    integral_finsetSum _ (fun i _ => (ho i).1)]
  simp_rw [fun a => (hr a).2, fun k => (ho k).2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
