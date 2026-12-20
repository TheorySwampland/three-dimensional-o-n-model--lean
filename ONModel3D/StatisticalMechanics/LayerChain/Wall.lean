module

public import ONModel3D.StatisticalMechanics.LayerChain.Limit
public import ONModel3D.StatisticalMechanics.LayerChain.Centered
public import ONModel3D.StatisticalMechanics.LayerChain.Union

/-! Extend the middle observation to a whole plane using bounded cylinders.
This is the passage from finite tests to the wall in center-plane/short.md,
lines 26–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open CenterPlane

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}
variable {k : Fin 3} {d : ℤ} {F G H : C(SpinConfiguration N,ℝ)}

theorem integral_zero_of_level {Z : SpinConfiguration N → ℝ} (hi : Integrable Z μ.toMeasure)
    (h : ∀ T : C(SpinConfiguration N,ℝ), OnLevel k d T →
      (∫ σ, T σ * Z σ ∂μ.toMeasure) = 0)
    (T : C(SpinConfiguration N,ℝ)) (hd : DependsOn (⇑T) {x : Site | x k = d}) :
    (∫ σ, T σ * Z σ ∂μ.toMeasure) = 0 := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  let S (n : ℕ) := (box n).filter (fun x => x k = d)
  let A (n : ℕ) := T.comp (keep (S n : Set Site) τ)
  have he (n : ℕ) : OnLevel k d (A n) :=
    ⟨S n,fun _ hx => (Finset.mem_filter.mp hx).2,fun _ _ hr =>
      congrArg T (dependsOn_keep _ τ hr)⟩
  have ht (σ : SpinConfiguration N) :
      Tendsto (fun n => A n σ) atTop (𝓝 (T σ)) := by
    have ha : Tendsto (fun n => keep (S n : Set Site) τ σ) atTop
        (𝓝 (keep {x : Site | x k = d} τ σ)) := by
      apply tendsto_pi_nhds.mpr
      intro x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_subset_box {x}] with n hn
      have hx := hn (Finset.mem_singleton_self x)
      simp [keep,S,hx]
    rw [← hd (x := keep {x : Site | x k = d} τ σ) (y := σ) (fun _ hx => keep_mem τ σ hx)]
    exact (T.continuous.tendsto _).comp ha
  have hlim : Tendsto (fun n => ∫ σ, A n σ * Z σ ∂μ.toMeasure) atTop
      (𝓝 (∫ σ, T σ * Z σ ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun σ => ‖T‖ * ‖Z σ‖)
      (fun n => (A n).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (hi.norm.const_mul _) (fun n => Eventually.of_forall fun σ => ?_)
      (Eventually.of_forall fun σ => (ht σ).mul tendsto_const_nhds)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (T.norm_coe_le_norm _) (norm_nonneg _)
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h (A n) (he n)).symm))

def Separate (μ : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F H : C(SpinConfiguration N,ℝ)) : Prop :=
  ∀ G : C(SpinConfiguration N,ℝ), DependsOn (⇑G) (plane k) →
    (∫ σ, F σ * G σ * H σ ∂μ.toMeasure) =
      conditionalProduct μ.toMeasure (observed N (plane k)) F G H

theorem Separate.symm (hs : Separate μ k F H) : Separate μ k H F := by
  intro G hd
  rw [conditionalProduct_swap,← hs G hd]
  apply integral_congr_ae
  filter_upwards with σ
  ac_rfl

theorem separate_finite (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = μ)
    (hF : OnLevel k (-1) F) (hH : OnLevel k 1 H) : Separate μ k F H := by
  intro G hd
  rw [conditionalProduct_iff_centered _ _ _ _ _ hd]
  let Z (σ : SpinConfiguration N) := H σ - μ.toMeasure[⇑H | observed N (plane k)] σ
  have hi : Integrable Z μ.toMeasure :=
    (H.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).sub integrable_condExp
  have hj : Integrable (fun σ => F σ * Z σ) μ.toMeasure :=
    hi.bdd_mul F.continuous.aestronglyMeasurable (Eventually.of_forall F.norm_coe_le_norm)
  have he (T : C(SpinConfiguration N,ℝ)) (hT : OnLevel k 0 T) :
      (∫ σ, T σ * (F σ * Z σ) ∂μ.toMeasure) = 0 := by
    have hT' : DependsOn (⇑T) (plane k) := by
      obtain ⟨_,hs,h⟩ := hT
      exact h.mono fun x hx => hs x hx
    refine Eq.trans ?_ ((conditionalProduct_iff_centered _ _ F T H hT').mp
      (integral_three_levels ht hg hu hF hT hH))
    apply integral_congr_ae
    filter_upwards with σ
    unfold Z
    ac_rfl
  refine Eq.trans ?_ (integral_zero_of_level hj he G hd)
  apply integral_congr_ae
  filter_upwards with σ
  unfold Z
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
