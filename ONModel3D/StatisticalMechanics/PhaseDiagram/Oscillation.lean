module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! Finite vectors of coordinate oscillation bounds. Updating one site
deletes its old oscillation and redistributes a bounded fraction nearby. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {S : Finset Site} {w : Site → ℝ} {β : ℝ}
  {F : C(SpinConfiguration N,ℝ)}

/-- An upper bound on the effect of changing each individual spin. -/
structure OscillationBound (F : C(SpinConfiguration N,ℝ)) (S : Finset Site) (w : Site → ℝ) :
    Prop where
  local_test : DependsOn F (S : Set Site)
  nonneg : ∀ i, 0 ≤ w i
  outside : ∀ i ∉ S, w i = 0
  change : ∀ i (σ τ : SpinConfiguration N), (∀ j, j ≠ i → σ j = τ j) → ‖F σ - F τ‖ ≤ w i

theorem oscillationBound_observe (F : C(Pattern N S,ℝ)) :
    OscillationBound (observe F) S (fun i => if i ∈ S then 2 * ‖F‖ else 0) := by
  have hl : DependsOn (observe F) (S : Set Site) :=
    fun _ _ h => congrArg F (funext fun i => h i.val i.property)
  refine ⟨hl,fun i => by split <;> positivity,fun _ h => ite_eq_right h,?_⟩
  intro i σ τ he
  split
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))
  · rename_i hi
    have hh : observe F σ = observe F τ :=
      hl fun j hj => he j fun h => hi (h ▸ hj)
    rw [hh,sub_self,norm_zero]

theorem OscillationBound.global_bound (h : OscillationBound F S w)
    (σ τ : SpinConfiguration N) : ‖F σ - F τ‖ ≤ ∑ i ∈ S, w i := by
  have he (T : Finset Site) (σ : SpinConfiguration N)
      (ht : ∀ i ∈ S, i ∉ T → σ i = τ i) : ‖F σ - F τ‖ ≤ ∑ i ∈ T, w i := by
    induction T using Finset.induction_on generalizing σ with
    | empty =>
      have hf : F σ = F τ := h.local_test fun i hi => ht i hi (Finset.notMem_empty _)
      simp [hf]
    | @insert i T hi ih =>
      let ρ := Function.update σ i (τ i)
      have h1 := h.change i σ ρ fun j hj => (Function.update_of_ne hj _ _).symm
      have h2 : ∀ j ∈ S, j ∉ T → ρ j = τ j := by
        intro j hj hn
        by_cases hji : j = i
        · subst j
          exact Function.update_self _ _ _
        · exact (Function.update_of_ne hji _ _).trans (ht j hj (by simp [hji,hn]))
      rw [Finset.sum_insert hi,← sub_add_sub_cancel (F σ) (F ρ) (F τ)]
      exact (norm_add_le _ _).trans (add_le_add h1 (ih ρ h2))
  exact he S σ fun _ hi hn => (hn hi).elim

def updateTest (β : ℝ) (y : Site) (F : C(SpinConfiguration N,ℝ)) :
    C(SpinConfiguration N,ℝ) :=
  ⟨resample β {y} F,continuous_resample _ _ _⟩

theorem dependsOn_updateTest (β : ℝ) (y : Site) (h : DependsOn F (S : Set Site)) :
    DependsOn (updateTest β y F) (↑(S ∪ neighborhood {y}) : Set Site) := by
  intro σ τ he
  have hn : ∀ i ∈ neighborhood {y}, σ i = τ i := fun i hi => he i (Finset.mem_union_right _ hi)
  have hf (η : Pattern N {y}) : F (fillRegion {y} σ η) = F (fillRegion {y} τ η) := by
    apply h
    intro i hi
    by_cases hy : i = y
    · subst i
      simp [fillRegion]
    · simp [fillRegion,hy,he i (Finset.mem_union_left _ hi)]
  simp only [updateTest,ContinuousMap.coe_mk,resample,finiteExpectation,hf,
    weight_eq_of_neighborhood hn]

theorem updateTest_same (β : ℝ) (y : Site) (F : C(SpinConfiguration N,ℝ))
    {σ τ : SpinConfiguration N} (h : ∀ i, i ≠ y → σ i = τ i) :
    updateTest β y F σ = updateTest β y F τ := by
  have he : fillRegion {y} σ (fun i => τ i.val) = τ := by
    funext i
    by_cases hi : i = y
    · subst i
      simp [fillRegion]
    · simp [fillRegion,hi,h i hi]
  have hr := resample_fill β {y} F σ (fun i => τ i.val)
  rw [he] at hr
  exact hr.symm

def redistribute (y : Site) (w : Site → ℝ) (i : Site) : ℝ :=
  (if i = y then 0 else w i) + if i ∈ neighborhood {y} then w y / 32 else 0
theorem redistribute_nonneg (hw : ∀ i, 0 ≤ w i) (y i : Site) :
    0 ≤ redistribute y w i := by
  unfold redistribute
  apply add_nonneg
  · split <;> simp [hw]
  · split <;> simp [hw,div_nonneg]

theorem updateTest_patternLaw (β : ℝ) (y : Site) (F : C(SpinConfiguration N,ℝ))
    (σ : SpinConfiguration N) :
    updateTest β y F σ = ∫ η, F (fillRegion {y} σ η)
      ∂(patternLaw β {y} (fun i => (σ i).val)).toMeasure :=
  (integral_patternLaw _ _ _ _).symm

theorem OscillationBound.update (h : OscillationBound F S w) (hβ : |β| ≤ 1/1000) (y : Site) :
    OscillationBound (updateTest β y F) (S ∪ neighborhood {y}) (redistribute y w) := by
  refine ⟨dependsOn_updateTest _ _ h.local_test,redistribute_nonneg h.nonneg y,?_,?_⟩
  · intro i hi
    have hs := mt (Finset.mem_union_left (neighborhood {y})) hi
    have hn := mt (Finset.mem_union_right S) hi
    simp [redistribute,h.outside i hs,hn]
  intro i σ τ he
  by_cases hy : i = y
  · subst i
    rw [updateTest_same β y F he,sub_self,norm_zero]
    exact redistribute_nonneg h.nonneg _ _
  let ρ (ζ : SpinConfiguration N) := patternLaw β {y} (fun j => (ζ j).val)
  let H (ζ : SpinConfiguration N) : C(Pattern N {y},ℝ) :=
    F.comp ⟨fillRegion {y} ζ,continuous_fill _ _⟩
  have h1 : ‖(∫ η, H σ η ∂(ρ σ).toMeasure) -
      (∫ η, H τ η ∂(ρ σ).toMeasure)‖ ≤ w i := by
    rw [← integral_sub ((H σ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((H τ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine (norm_integral_le_of_norm_le_const (C := w i) ?_).trans_eq (by simp)
    filter_upwards with η
    apply h.change
    intro j hj
    by_cases hjy : j = y <;> simp [fillRegion,hjy,he j hj]
  have h2 : ‖(∫ η, H τ η ∂(ρ σ).toMeasure) - (∫ η, H τ η ∂(ρ τ).toMeasure)‖ ≤
      if i ∈ neighborhood {y} then w y / 32 else 0 := by
    split
    · apply patternLaw_comparison hβ σ τ (H τ) (c := F τ) _ (h.nonneg y)
      intro η
      apply h.change
      intro j hj
      simp [fillRegion,hj]
    · rename_i hn
      have he' : ∀ j ∈ neighborhood {y}, σ j = τ j :=
        fun j hj => he j fun hji => hn (hji ▸ hj)
      simp only [ρ, integral_patternLaw, finiteExpectation,weight_eq_of_neighborhood he',
        sub_self,norm_zero,le_refl]
  rw [updateTest_patternLaw,updateTest_patternLaw,redistribute,ite_eq_right hy]
  rw [← sub_add_sub_cancel _ (∫ η, H τ η ∂(ρ σ).toMeasure) _]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

theorem redistribute_other (hw : ∀ i, 0 ≤ w i) {y i : Site} (hi : i ≠ y) :
    w i ≤ redistribute y w i := by
  rw [redistribute,ite_eq_right hi]
  apply le_add_of_nonneg_right
  split <;> simp [hw,div_nonneg]

theorem OscillationBound.redistribute_total (h : OscillationBound F S w)
    {y : Site} (hy : y ∈ S) :
    ∑ i ∈ S ∪ neighborhood {y}, redistribute y w i ≤ (∑ i ∈ S, w i) - w y / 2 := by
  let D := S ∪ neighborhood {y}
  have hs : S ⊆ D := Finset.subset_union_left
  have he : (∑ i ∈ D, w i) = ∑ i ∈ S, w i :=
    (Finset.sum_subset hs fun i _ hi => h.outside i hi).symm
  have h1 : (∑ i ∈ D, if i = y then (0 : ℝ) else w i) = (∑ i ∈ S, w i) - w y := by
    rw [← he,← Finset.sum_erase_add D (fun i => if i = y then (0 : ℝ) else w i) (hs hy),
      ← Finset.sum_erase_add D w (hs hy)]
    simp only [↓reduceIte,add_zero,add_sub_cancel_right]
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_right (Finset.mem_erase.mp hi).1
  have h2 : (∑ i ∈ D, if i ∈ neighborhood {y} then w y / 32 else 0) =
      (neighborhood {y}).card * (w y / 32) := by
    rw [← Finset.sum_filter,show D.filter (· ∈ neighborhood {y}) = neighborhood {y} by
      ext; simp [D],Finset.sum_const,nsmul_eq_mul]
  unfold redistribute
  rw [Finset.sum_add_distrib,h1,h2]
  have hm : ((neighborhood {y}).card : ℝ) ≤ 13 := by exact_mod_cast neighborhood_singleton_card y
  nlinarith [mul_le_mul_of_nonneg_right hm (h.nonneg y),h.nonneg y]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
