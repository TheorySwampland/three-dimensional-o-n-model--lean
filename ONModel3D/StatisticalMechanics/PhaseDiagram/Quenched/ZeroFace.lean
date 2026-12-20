module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Extreme

/-! The closed-face choice of an ergodic representative in
continuity/marginal.md, lines 45–59. A nonnegative expectation vanishing
in the limit also vanishes at both ends of any proper decomposition. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory
open scoped Topology NNReal

variable {N : ℕ+} {β : ℝ}

private theorem tendsto_zero_endpoint {ν μ ρ : ProbabilityMeasure (SpinConfiguration N)}
    (F : ℕ → C(SpinConfiguration N,ℝ)) (hf : ∀ n σ, 0 ≤ F n σ)
    (hl : Tendsto (fun n => readings ν (F n)) atTop (𝓝 0))
    (hs : ν.toMeasure ∈ openSegment ℝ≥0 μ.toMeasure ρ.toMeasure) :
    Tendsto (fun n => readings μ (F n)) atTop (𝓝 0) := by
  obtain ⟨a,b,ha,hb,_,he⟩ := readings_openSegment hs
  have ht := hl.div_const a
  rw [zero_div] at ht
  refine squeeze_zero (fun n => integral_nonneg (hf n)) (fun n => ?_) ht
  have h := congrFun he (F n)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [le_div_iff₀ ha, mul_comm, ← h]
  exact le_add_of_nonneg_right (mul_nonneg hb.le (integral_nonneg (hf n)))

theorem exists_ergodic_zero {ι : Type*} (F : ι → ℕ → C(SpinConfiguration N,ℝ))
    (hf : ∀ i n σ, 0 ≤ F i n σ) (S : Set (ProbabilityMeasure (SpinConfiguration N)))
    (hs : IsCompact S) (hn : S.Nonempty)
    (hS : ∀ μ, μ ∈ S ↔ IsTranslationInvariant μ ∧ IsGibbsState β μ ∧
      ∀ i, Tendsto (fun n => ∫ σ, F i n σ ∂μ.toMeasure) atTop (𝓝 0)) :
    ∃ ν ∈ S, IsErgodicGibbsState β ν := by
  obtain ⟨ν,hν,hex⟩ := exists_extreme_law hs hn
  obtain ⟨ht,hg,hl⟩ := (hS ν).mp hν
  refine ⟨ν, hν, ergodic_of_stationary_extreme ht hg ?_⟩
  intro μ ρ tμ gμ tρ gρ hseg
  refine hex μ ((hS μ).mpr ⟨tμ,gμ,?_⟩) ρ ((hS ρ).mpr ⟨tρ,gρ,?_⟩) hseg
  · exact fun i => tendsto_zero_endpoint (F i) (hf i) (hl i) hseg
  · rw [openSegment_symm] at hseg
    exact fun i => tendsto_zero_endpoint (F i) (hf i) (hl i) hseg

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
