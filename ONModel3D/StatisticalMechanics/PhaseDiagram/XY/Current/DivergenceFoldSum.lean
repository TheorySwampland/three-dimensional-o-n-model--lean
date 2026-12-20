module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceFoldLaw

/-! Forget the two orientations and sum over their finite fibre. The
source-free law projects to a probability law on matching base data.
Its first-layer marginal agrees with the original one-layer draw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory
open scoped Classical

variable {Λ T : Finset Site} {β : ℝ}

theorem sum_foldedMass_pack (β : ℝ) {h : T ⊆ Λ} {d g : ↥Λ → ℤ}
    (hz : ∀ z : ↥T, d ⟨z.val,h z.property⟩ = 0 ∧ g ⟨z.val,h z.property⟩ = 0)
    (b : FoldBase Λ T) :
    (∑ a : FoldChoice b.1.1, foldedMass β Λ T h d g (packFold b a)) =
      ∑ _ : {a // FoldAccept h b d g a}, foldWeight β b := by
  simp only [foldedMass_pack β hz,← Finset.sum_filter]
  exact Finset.sum_subtype (p := FoldAccept h b d g) _
    (fun _ => by simp) (fun _ => foldWeight β b)

theorem hasSum_foldWeight_site (hβ : 0 ≤ β) (h : T ⊆ Λ) (x : ↥Λ)
    (hx : x.val ∉ T) (q : ℕ) :
    HasSum (fun i : FoldIndex h =>
      ∑ _ : {a // FoldAccept h i.val (Pi.single x (q : ℤ)) 0 a}, foldWeight β i.val)
      (moment (plusLaw β Λ) (siteCharge x.val ^ q)).re := by
  let d : ↥Λ → ℤ := Pi.single x (q : ℤ)
  have hz (z : ↥T) : d ⟨z.val,h z.property⟩ = 0 ∧ (0 : ↥Λ → ℤ) ⟨z.val,h z.property⟩ = 0 := by
    have hne : (⟨z.val,h z.property⟩ : ↥Λ) ≠ x :=
      fun he => hx ((congrArg Subtype.val he) ▸ z.property)
    exact ⟨Pi.single_eq_of_ne hne _,rfl⟩
  let f := fun b : FoldBase Λ T => ∑ _ : {a // FoldAccept h b d 0 a}, foldWeight β b
  have hf (b : FoldBase Λ T) : HasSum
      (fun a : FoldChoice b.1.1 => foldedMass β Λ T h d 0 (packFold b a)) (f b) := by
    unfold f
    rw [← sum_foldedMass_pack β hz]
    exact hasSum_fintype _
  have hs := ((foldEquiv Λ T).hasSum_iff.mpr (hasSum_foldedMass_site hβ h x q)).sigma hf
  have hsup : Function.support f ⊆ {b : FoldBase Λ T |
      Segment.Matches h b.1.1 b.1.2 ∧ Segment.Matches h b.1.1 b.2} := by
    intro b hb
    by_contra hn
    have : IsEmpty {a // FoldAccept h b d 0 a} := ⟨fun a => hn a.property.matches⟩
    exact hb (by simp [f])
  exact (hasSum_subtype_iff_of_support_subset hsup).mpr hs

theorem measurable_foldBase : Measurable (foldBase (Λ := Λ) (T := T)) := by
  have : Countable (Decorated Λ T) := inferInstance
  exact measurable_of_countable _

theorem measurableSet_foldBase (s : Set (FoldBase Λ T)) : MeasurableSet s := by
  have : Countable (Segment.BoxShape Λ × (↥T → SitePair)) := inferInstance
  exact (Set.to_countable s).measurableSet

theorem foldIndex_embedding (h : T ⊆ Λ) :
    MeasurableEmbedding (Subtype.val : FoldIndex h → FoldBase Λ T) :=
  MeasurableEmbedding.subtypeVal (s := {b : FoldBase Λ T |
    Segment.Matches h b.1.1 b.1.2 ∧ Segment.Matches h b.1.1 b.2}) (measurableSet_foldBase _)

theorem foldBase_ae (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    ∀ᵐ b ∂(foldedLaw hβ Λ T h).toMeasure.map foldBase,
      b ∈ Set.range (Subtype.val : FoldIndex h → FoldBase Λ T) := by
  rw [ae_map_iff measurable_foldBase.aemeasurable (measurableSet_foldBase _)]
  filter_upwards [foldedLaw_matches hβ h] with p hp
  exact ⟨⟨foldBase p,hp⟩,rfl⟩

/-- The unoriented data are supported on the two matching constraints. -/
def foldBaseLaw (hβ : 0 ≤ β) (h : T ⊆ Λ) : ProbabilityMeasure (FoldIndex h) := by
  let μ := (foldedLaw hβ Λ T h).toMeasure.map foldBase
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_foldBase.aemeasurable).mpr inferInstance
  exact ⟨μ.comap Subtype.val,
    MeasurableEmbedding.isProbabilityMeasure_comap (foldIndex_embedding h) (foldBase_ae hβ h)⟩

theorem foldBaseLaw_map (hβ : 0 ≤ β) (h : T ⊆ Λ) :
    (foldBaseLaw hβ h).toMeasure.map Subtype.val = (foldedLaw hβ Λ T h).toMeasure.map foldBase := by
  change (((foldedLaw hβ Λ T h).toMeasure.map foldBase).comap
    (Subtype.val : FoldIndex h → FoldBase Λ T)).map Subtype.val = _
  rw [(foldIndex_embedding h).map_comap]
  exact Measure.restrict_eq_self_of_ae_mem (foldBase_ae hβ h)

theorem foldBaseLaw_first (hβ : 0 ≤ β) (h : T ⊆ Λ)
    (A : Segment.BoxShape Λ → (↥T → SitePair) → Prop) :
    (foldBaseLaw hβ h).toMeasure.real {i | A i.val.1.1 i.val.1.2} =
      (decoratedLaw hβ Λ T h).toMeasure.real {p | A (Segment.size p.1) p.2} := by
  let s := {b : FoldBase Λ T | A b.1.1 b.1.2}
  have he : (foldBaseLaw hβ h).toMeasure.real {i | A i.val.1.1 i.val.1.2} =
      ((foldBaseLaw hβ h).toMeasure.map Subtype.val).real s := by
    rw [measureReal_def,measureReal_def,
      Measure.map_apply measurable_subtypeVal (measurableSet_foldBase _)]
    rfl
  rw [he,foldBaseLaw_map,← (foldedLaw_fst hβ h).map_eq,measureReal_def,measureReal_def,
    Measure.map_apply measurable_foldBase (measurableSet_foldBase _),
    Measure.map_apply measurable_fst MeasurableSet.of_discrete]
  rfl

theorem packFold_injective (b : FoldBase Λ T) : Function.Injective (packFold b) :=
  fun _ _ he => sigma_mk_injective (β := fun i : FoldBase Λ T => FoldChoice i.1.1)
    (i := b) ((foldEquiv Λ T).injective he)

theorem foldBase_fibre (b : FoldBase Λ T) :
    foldBase ⁻¹' {b} = (↑(Finset.univ.image (packFold b)) : Set (Folded Λ T)) := by
  ext p
  rw [Set.mem_preimage,Set.mem_singleton_iff,Finset.mem_coe,Finset.mem_image]
  constructor
  · intro hp
    subst b
    exact ⟨fun e => (p.1.1 e).2,Finset.mem_univ _,rfl⟩
  · rintro ⟨a,_,rfl⟩
    exact foldBase_packFold b a

theorem foldBaseLaw_singleton (hβ : 0 ≤ β) (h : T ⊆ Λ) (i : FoldIndex h) :
    (foldBaseLaw hβ h).toMeasure.real {i} =
      ∑ _ : {a // FoldAccept h i.val 0 0 a}, foldWeight β i.val := by
  have he : (foldBaseLaw hβ h).toMeasure.real {i} =
      (foldedLaw hβ Λ T h).toMeasure.real (foldBase ⁻¹' {i.val}) := by
    change (((foldedLaw hβ Λ T h).toMeasure.map foldBase).comap
      (Subtype.val : FoldIndex h → FoldBase Λ T)).real {i} = _
    rw [measureReal_def,(foldIndex_embedding h).comap_apply,Set.image_singleton,
      Measure.map_apply measurable_foldBase (measurableSet_singleton _)]
    rfl
  rw [he,foldBase_fibre,← sum_measureReal_singleton,Finset.sum_image (packFold_injective i.val).injOn]
  simp only [foldedLaw_singleton]
  exact sum_foldedMass_pack β (h := h) (d := 0) (g := 0) (fun _ => ⟨rfl,rfl⟩) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
