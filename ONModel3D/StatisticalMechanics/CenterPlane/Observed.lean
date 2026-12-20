module

public import ONModel3D.StatisticalMechanics.Region

/-! Conditioning on a set of observed sites as in center-plane/short.md,
lines 26–30 and 46–61. The increasing finite windows generate the
observation σ-algebra of the entire region. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory

@[instance_reducible] def observed (N : ℕ+) (U : Set Site) :
    MeasurableSpace (SpinConfiguration N) where
  MeasurableSet' E := MeasurableSet E ∧ ∀ σ τ : SpinConfiguration N,
    (∀ x ∈ U, σ x = τ x) → (σ ∈ E ↔ τ ∈ E)
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ _ _ => Iff.rfl⟩
  measurableSet_compl _ h := ⟨h.1.compl, fun σ τ he => not_congr (h.2 σ τ he)⟩
  measurableSet_iUnion _ h := by
    refine ⟨MeasurableSet.iUnion fun i => (h i).1, fun σ τ he => ?_⟩
    simp only [Set.mem_iUnion]
    exact exists_congr fun i => (h i).2 σ τ he

theorem observed_le (N : ℕ+) (U : Set Site) :
    observed N U ≤ (inferInstance : MeasurableSpace (SpinConfiguration N)) := fun _ h => h.1

variable {N : ℕ+} {U V : Set Site} {Y : Type*} [MeasurableSpace Y]
    {f : SpinConfiguration N → Y}

theorem observed_mono (h : U ⊆ V) : observed N U ≤ observed N V := by
  intro E hE
  exact ⟨hE.1, fun σ τ he => hE.2 σ τ (fun x hx => he x (h hx))⟩

theorem measurable_observed (hm : Measurable f) (hd : DependsOn f U) :
    Measurable[observed N U] f := by
  intro E hE
  exact ⟨hm hE, fun σ τ he => by rw [Set.mem_preimage, Set.mem_preimage, hd he]⟩

theorem dependsOn_of_observed [MeasurableSingletonClass Y] (hm : Measurable[observed N U] f) :
    DependsOn f U := by
  intro σ τ he
  exact ((hm (measurableSet_singleton (f τ))).2 σ τ he).mpr rfl

theorem iSup_observed (N : ℕ+) (U : Set Site) :
    (⨆ n : ℕ, observed N (U ∩ (box n : Set Site))) = observed N U := by
  refine le_antisymm (iSup_le fun _ => observed_mono Set.inter_subset_left) ?_
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  have hm : Measurable[⨆ n : ℕ, observed N (U ∩ (box n : Set Site))] (keep U τ) := by
    refine @Measurable.of_eval (SpinConfiguration N) Site (fun _ => Spin N)
      (⨆ n : ℕ, observed N (U ∩ (box n : Set Site))) _ (keep U τ) fun x => ?_
    obtain ⟨n, hn⟩ := (eventually_subset_box {x}).exists
    have hd : DependsOn (fun σ => keep U τ σ x) (U ∩ (box n : Set Site)) := by
      intro σ ρ he
      by_cases hx : x ∈ U
      · simpa only [keep_mem _ _ hx] using he x ⟨hx, hn (Finset.mem_singleton_self x)⟩
      · simp [keep, hx]
    have hc : Continuous (fun σ => keep U τ σ x) := (continuous_apply x).comp (keep U τ).continuous
    exact (measurable_observed hc.measurable hd).mono
      (le_iSup (fun m : ℕ => observed N (U ∩ (box m : Set Site))) n) le_rfl
  intro E hE
  have he : keep U τ ⁻¹' E = E :=
    Set.ext fun σ => hE.2 _ _ (fun _ hx => keep_mem τ σ hx)
  rw [← he]
  exact hm hE.1

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
