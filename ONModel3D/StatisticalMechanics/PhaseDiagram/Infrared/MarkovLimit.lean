module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.MarkovFixed
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Relaxation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Identification

/-! The limit of the lazy averages preserves inner products against every
fixed observable. In an ergodic state the limit is constant, and testing
against the constant one identifies its value with the initial mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem exists_markov_limit (hi : IsTranslationInvariant μ) (f : Lp ℝ 2 μ.toMeasure) :
    ∃ g : Lp ℝ 2 μ.toMeasure, markov hi g = g ∧
      Tendsto (fun n : ℕ => (markov hi ^ n) f) atTop (𝓝 g) ∧
      ∀ u, markov hi u = u → ⟪g,u⟫_ℝ = ⟪f,u⟫_ℝ := by
  obtain ⟨g,hg,ht⟩ := tendsto_pow_of_positive_contraction (markov hi)
    (inner_markov_nonneg hi) (markov_symmetric hi) (markov_contraction hi) f
  refine ⟨g,hg,ht,?_⟩
  intro u hu
  have hp (n : ℕ) : ⟪(markov hi ^ n) f,u⟫_ℝ = ⟪f,u⟫_ℝ := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,markov_symmetric,hu,ih]
  exact tendsto_nhds_unique (ht.inner tendsto_const_nhds)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hp n).symm))

theorem markov_const (hi : IsTranslationInvariant μ) (c : ℝ) :
    markov hi (ContinuousMap.toLp 2 μ.toMeasure ℝ (ContinuousMap.const _ c)) =
      ContinuousMap.toLp 2 μ.toMeasure ℝ (ContinuousMap.const _ c) := by
  apply markov_toLp
  intro σ
  simp only [ContinuousMap.const_apply,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat]
  ring

private theorem inner_one (f : Lp ℝ 2 μ.toMeasure) :
    ⟪f,ContinuousMap.toLp 2 μ.toMeasure ℝ (ContinuousMap.const _ (1 : ℝ))⟫_ℝ =
      ∫ σ, f σ ∂μ.toMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ.toMeasure
    (ContinuousMap.const _ (1 : ℝ))] with σ hσ
  rw [Real.inner_apply,hσ,ContinuousMap.const_apply,mul_one]

theorem tendsto_markov_pow_L2 (he : IsErgodicGibbsState β μ) (f : Lp ℝ 2 μ.toMeasure) :
    Tendsto (fun n : ℕ => (markov he.2.1 ^ n) f) atTop
      (𝓝 (ContinuousMap.toLp 2 μ.toMeasure ℝ (ContinuousMap.const _ (∫ σ, f σ ∂μ.toMeasure)))) := by
  obtain ⟨g,hg,ht,hproj⟩ := exists_markov_limit he.2.1 f
  obtain ⟨c,hc⟩ := invariant_ae_constant he (Lp.stronglyMeasurable g).measurable
    (invariant_of_markov_fixed he.2.1 hg)
  have hm := hproj _ (markov_const he.2.1 1)
  rw [inner_one,inner_one,integral_congr_ae (show g =ᵐ[μ.toMeasure] fun _ => c from hc),
    integral_const,probReal_univ,one_smul] at hm
  rw [← hm]
  have heq : g = ContinuousMap.toLp 2 μ.toMeasure ℝ (ContinuousMap.const _ c) := by
    apply Lp.ext
    exact (show g =ᵐ[μ.toMeasure] fun _ => c from hc).trans
      (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ.toMeasure (ContinuousMap.const _ c)).symm
  rwa [← heq]

theorem tendsto_markov_pow (he : IsErgodicGibbsState β μ) (F : C(SpinConfiguration N, ℝ)) :
    Tendsto (fun n : ℕ => (markov he.2.1 ^ n) (ContinuousMap.toLp 2 μ.toMeasure ℝ F))
      atTop (𝓝 (ContinuousMap.toLp 2 μ.toMeasure ℝ
        (ContinuousMap.const _ (∫ σ, F σ ∂μ.toMeasure)))) := by
  have h := tendsto_markov_pow_L2 he (ContinuousMap.toLp 2 μ.toMeasure ℝ F)
  rwa [integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) μ.toMeasure F)] at h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
