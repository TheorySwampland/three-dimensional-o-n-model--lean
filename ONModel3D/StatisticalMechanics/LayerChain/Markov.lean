module

public import ONModel3D.StatisticalMechanics.LayerChain.Wall

/-! Given the middle plane, the two neighboring layers are conditionally
independent under a unique stationary Gibbs law. Both tests may also read
the wall, as required for center-plane/short.md, formula (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open CenterPlane

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {k : Fin 3} {d : ℤ} {F G H : C(SpinConfiguration N,ℝ)}

theorem separate_of_level (h : ∀ T : C(SpinConfiguration N,ℝ), OnLevel k d T → Separate μ k T H)
    (hF : DependsOn (⇑F) ({y : Site | y k = d} ∪ plane k)) : Separate μ k F H := by
  let Z (σ : SpinConfiguration N) := H σ - μ.toMeasure[⇑H | observed N (plane k)] σ
  have hi : Integrable Z μ.toMeasure :=
    (H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).sub integrable_condExp
  intro G hG
  rw [conditionalProduct_iff_centered _ _ _ _ _ hG]
  have hd : DependsOn (⇑(F*G)) ({y : Site | y k = d} ∪ plane k) :=
    fun _ _ he => congrArg₂ (· * ·) (hF he) (hG fun x hx => he x (.inr hx))
  refine integral_union_zero hi ?_ (F*G) hd
  intro A hA B hB
  have hj : Integrable (fun σ => B σ * Z σ) μ.toMeasure :=
    hi.bdd_mul B.continuous.aestronglyMeasurable (Eventually.of_forall B.norm_coe_le_norm)
  simp only [mul_assoc]
  apply integral_zero_of_level hj _ A hA
  intro T hT
  have he := (conditionalProduct_iff_centered _ _ T B H hB).mp (h T hT B hB)
  simpa only [Z,mul_assoc] using he

theorem separate_of_unique (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = μ)
    (hF : DependsOn (⇑F) ({y : Site | y k = -1} ∪ plane k))
    (hH : DependsOn (⇑H) ({y : Site | y k = 1} ∪ plane k)) : Separate μ k F H := by
  apply separate_of_level _ hF
  intro A hA
  exact (separate_of_level (fun _ hB => (separate_finite ht hg hu hA hB).symm) hH).symm

theorem Separate.condExp_eq (hs : Separate μ k F H) :
    μ.toMeasure[⇑(F * H) | observed N (plane k)] =ᵐ[μ.toMeasure]
      μ.toMeasure[⇑F | observed N (plane k)] * μ.toMeasure[⇑H | observed N (plane k)] := by
  have hi : Integrable (μ.toMeasure[⇑F | observed N (plane k)]) μ.toMeasure := integrable_condExp
  have hj : Integrable (μ.toMeasure[⇑H | observed N (plane k)]) μ.toMeasure := integrable_condExp
  have hb : ∀ᵐ σ ∂μ.toMeasure, ‖(μ.toMeasure[⇑H | observed N (plane k)]) σ‖ ≤ ‖H‖ := by
    simp only [Real.norm_eq_abs]
    exact condExp_abs_le μ.toMeasure (observed N (plane k)) fun σ => by
      rw [← Real.norm_eq_abs]
      exact H.norm_coe_le_norm σ
  refine condExp_eq_of_tests ((F*H).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hi.mul_bdd hj.aestronglyMeasurable hb)
    (stronglyMeasurable_condExp.measurable.mul stronglyMeasurable_condExp.measurable) ?_
  intro G hG
  refine Eq.trans ?_ ((hs G hG).trans ?_)
  · apply integral_congr_ae
    filter_upwards with σ
    rw [ContinuousMap.mul_apply,mul_right_comm]
  · apply integral_congr_ae
    filter_upwards with σ
    rw [Pi.mul_apply,mul_right_comm]

theorem three_layer_markov (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = μ)
    (hF : DependsOn (⇑F) ({y : Site | y k = -1} ∪ plane k))
    (hH : DependsOn (⇑H) ({y : Site | y k = 1} ∪ plane k)) :
    μ.toMeasure[⇑(F * H) | observed N (plane k)] =ᵐ[μ.toMeasure]
      μ.toMeasure[⇑F | observed N (plane k)] * μ.toMeasure[⇑H | observed N (plane k)] :=
  (separate_of_unique ht hg hu hF hH).condExp_eq

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
