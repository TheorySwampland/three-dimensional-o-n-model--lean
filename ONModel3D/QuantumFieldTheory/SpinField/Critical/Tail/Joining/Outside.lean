module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining.Law

/-! Conditioning on the complement of a finite set. The full DLR
kernel fixes every exterior event, so the continuous update is a
version of the conditional mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining

open MeasureTheory Filter StatisticalMechanics
open Set

variable {N : ℕ+} {μ : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

@[instance_reducible] def outside (N : ℕ+) (Λ : Finset Site) :
    MeasurableSpace (SpinConfiguration N) where
  MeasurableSet' E := MeasurableSet E ∧ ∀ σ τ : SpinConfiguration N,
    (∀ x ∉ Λ, σ x = τ x) → (σ ∈ E ↔ τ ∈ E)
  measurableSet_empty := ⟨MeasurableSet.empty,fun _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl,fun σ τ he => not_congr (h.2 σ τ he)⟩
  measurableSet_iUnion _ h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1,fun σ τ he => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => (h i).2 σ τ he

theorem outside_le (N : ℕ+) (Λ : Finset Site) :
    outside N Λ ≤ (inferInstance : MeasurableSpace (SpinConfiguration N)) := fun _ h => h.1

theorem exterior_le_outside (N : ℕ+) (Λ : Finset Site) : exterior N ≤ outside N Λ :=
  fun _ h => ⟨h.1,h.2 Λ⟩

theorem measurable_resample_outside (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ)) :
    Measurable[outside N Λ] (resample β Λ F) := by
  intro s hs
  refine ⟨(continuous_resample β Λ F).measurable hs,fun σ τ h => ?_⟩
  have hfill : fillRegion Λ σ (fun j => τ j.val) = τ := by
    funext x
    by_cases hx : x ∈ Λ
    · simp [fillRegion,hx]
    · simp [fillRegion,hx,h x hx]
  have he := resample_fill β Λ F σ (fun j => τ j.val)
  rw [hfill] at he
  simp only [mem_preimage,he]

theorem update_indicator (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ))
    {E : Set (SpinConfiguration N)} (hE : MeasurableSet[outside N Λ] E)
    (σ : SpinConfiguration N) :
    (∫ τ, E.indicator (⇑F) τ ∂(updateLaw β Λ σ).toMeasure) =
      E.indicator (resample β Λ F) σ := by
  have hm := outside_le N Λ _ hE
  have hset (η : Pattern N Λ) : fillRegion Λ σ η ∈ E ↔ σ ∈ E :=
    hE.2 _ _ (fun x hx => by simp [fillRegion,hx])
  unfold updateLaw volumeLaw
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (continuous_fill Λ σ).measurable.aemeasurable (F.continuous.aestronglyMeasurable.indicator hm)]
  by_cases h : σ ∈ E
  · simp only [indicator_of_mem h,show ∀ η, fillRegion Λ σ η ∈ E from fun η => (hset η).mpr h,
      indicator_of_mem]
    exact integral_patternLaw _ _ _ _
  · simp [Set.indicator,hset,h]

theorem resample_condExp (hg : IsGibbsState β μ) (Λ : Finset Site)
    (F : C(SpinConfiguration N,ℝ)) :
    resample β Λ F =ᵐ[μ.toMeasure] μ.toMeasure[⇑F | outside N Λ] := by
  have hi : Integrable F μ.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (resample β Λ F) μ.toMeasure :=
    (continuous_resample β Λ F).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ae_eq_condExp_of_forall_setIntegral_eq (outside_le N Λ) hi
    (fun _ _ _ => hj.integrableOn) ?_ ((measurable_resample_outside β Λ F).stronglyMeasurable
      |>.aestronglyMeasurable)
  intro E hE _
  have he := outside_le N Λ _ hE
  rw [← integral_indicator he,← integral_indicator he,integral_update_of_gibbs hg Λ (hi.indicator he)]
  exact integral_congr_ae (Eventually.of_forall fun σ => (update_indicator β Λ F hE σ).symm)

def updated (β : ℝ) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ)) :
    C(SpinConfiguration N,ℝ) := ⟨_,continuous_resample β Λ F⟩

theorem P_resample (hg : IsGibbsState β μ) (Λ : Finset Site) (F : C(SpinConfiguration N,ℝ)) :
    P μ (updated β Λ F) =ᵐ[μ.toMeasure] P μ F :=
  (condExp_congr_ae (resample_condExp hg Λ F)).trans
    (condExp_condExp_of_le (exterior_le_outside N Λ) (outside_le N Λ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Joining
end
