module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlueLoopMask

/-! Transfer the reversal identity for a fixed finite mask to the full
paired law. Any given cylinder and the mask fit in every sufficiently
large box. Equality on these cylinders determines both finite measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

namespace Loop

variable {β : ℝ} {D : Finset Address} {Λ : Finset Site}
  {S : Finset LatticeBond} {T : Finset Site} {A : Set Network}

def Reads (S : Finset LatticeBond) (T : Finset Site) (A : Set Network) : Prop :=
  ∀ ω η : Network, (∀ e ∈ S, ω.1 e = η.1 e) → (∀ x ∈ T, ω.2 x = η.2 x) →
    (ω ∈ A ↔ η ∈ A)

theorem Reads.cut_eq (ha : Reads S T A) (hs : S ⊆ incidentBonds Λ) (ht : T ⊆ Λ) :
    cut Λ Λ ⁻¹' (cut Λ Λ '' A) = A := by
  refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
  rintro η ⟨ω,hω,h⟩
  exact (ha ω η (fun e he => congrFun (congrArg Prod.fst h) ⟨e,hs he⟩)
    (fun x hx => congrFun (congrArg Prod.snd h) ⟨x,ht hx⟩)).mp hω

theorem Reads.preimage (ha : Reads S T A) (D : Finset Address) :
    Reads S T (reverse D ⁻¹' A) := by
  intro ω η hs ht
  refine ha (reverse D ω) (reverse D η) ?_ ht
  exact fun e he => congrArg (turnTape (fun k => mask D (referenceAt e k))) (hs e he)

theorem Reads.inter_paired (ha : Reads S T A) (D : Finset Address) :
    Reads S (T ∪ bases D) (A ∩ paired D) := by
  intro ω η hs ht
  exact and_congr (ha ω η hs (fun x hx => ht x (Finset.mem_union_left _ hx)))
    (paired_congr D (fun x hx => ht x (Finset.mem_union_right _ hx)))

theorem volume_preimage (hβ : 0 ≤ β) (hc : CrossClosed D) (h : bases D ⊆ Λ)
    (ha : Reads S T A) (hs : S ⊆ incidentBonds Λ) (ht : T ⊆ Λ) :
    (networkVolume hβ Λ).toMeasure.real (reverse D ⁻¹' A ∩ paired D) =
      (networkVolume hβ Λ).toMeasure.real (A ∩ paired D) := by
  let B := cut Λ Λ '' A
  have he : reverse D ⁻¹' A = cut Λ Λ ⁻¹' (boxTurn (boxMask Λ D) ⁻¹' B) := by
    have he' : cut Λ Λ ⁻¹' B = A := ha.cut_eq hs ht
    rw [← he']
    exact Set.ext fun ω => by
      simp only [Set.mem_preimage,cut_reverse]
  have hm := preserving_boxTurn hβ (internal_boxMask hc h)
  have hb : MeasurableSet B := .of_discrete
  have hu := hm.measureReal_preimage hb.nullMeasurableSet
  rw [measureReal_restrict_apply (hm.measurable hb),measureReal_restrict_apply hb] at hu
  rw [he,← ha.cut_eq hs ht,← cut_paired hc h,← Set.preimage_inter,← Set.preimage_inter,
    networkVolume_event hβ (Finset.Subset.refl Λ),networkVolume_event hβ (Finset.Subset.refl Λ)]
  exact hu

theorem law_preimage (hβ : 0 ≤ β) (hc : CrossClosed D) (ha : Reads S T A) :
    (networkLaw hβ).toMeasure.real (reverse D ⁻¹' A ∩ paired D) =
      (networkLaw hβ).toMeasure.real (A ∩ paired D) := by
  have hp := tendsto_network_event hβ S (T ∪ bases D) _ ((ha.preimage D).inter_paired D)
    (Ω := id) (fun U => eventually_ge_atTop U)
  have hq := tendsto_network_event hβ S (T ∪ bases D) _ (ha.inter_paired D)
    (Ω := id) (fun U => eventually_ge_atTop U)
  refine tendsto_nhds_unique_of_eventuallyEq hp hq ?_
  filter_upwards [eventually_ge_atTop (S.image Prod.fst),eventually_ge_atTop T,
    eventually_ge_atTop (bases D)] with Λ hs ht hd
  exact volume_preimage hβ hc hd ha
    (fun e he => mem_incident.mpr (.inl (hs (Finset.mem_image_of_mem _ he)))) ht

theorem measure_ext {μ ν : Measure Network} [IsFiniteMeasure μ]
    (he : ∀ (S : Finset LatticeBond) (T : Finset Site) (A : Set Network),
      MeasurableSet A → Reads S T A → μ A = ν A) :
    μ = ν := by
  have h₁ : IsCountablySpanning (measurableCylinders (fun _ : LatticeBond => BondTape)) :=
    ⟨fun _ => Set.univ,fun _ => univ_mem_measurableCylinders _,Set.iUnion_const _⟩
  have h₂ : IsCountablySpanning (measurableCylinders (fun _ : Site => SitePair)) :=
    ⟨fun _ => Set.univ,fun _ => univ_mem_measurableCylinders _,Set.iUnion_const _⟩
  refine ext_of_generate_finite _
    (generateFrom_eq_prod generateFrom_measurableCylinders generateFrom_measurableCylinders
      h₁ h₂).symm (isPiSystem_measurableCylinders.prod isPiSystem_measurableCylinders) ?_
    (he ∅ ∅ Set.univ MeasurableSet.univ (fun _ _ _ _ => Iff.rfl))
  rintro _ ⟨C,hC,E,hE,rfl⟩
  obtain ⟨S,c,hc,rfl⟩ := (mem_measurableCylinders _).mp hC
  obtain ⟨T,d,hd,rfl⟩ := (mem_measurableCylinders _).mp hE
  refine he S T _ ((hc.cylinder S).prod (hd.cylinder T)) ?_
  intro ω η h₁' h₂'
  have hS : S.restrict ω.1 = S.restrict η.1 := funext fun i => h₁' i.val i.property
  have hT : T.restrict ω.2 = T.restrict η.2 := funext fun i => h₂' i.val i.property
  simp only [Set.mem_prod,mem_cylinder,hS,hT]

/-- A fixed finite set of copies may be reversed on its paired event.
There is no change to the edge multiplicities or the matching variables. -/
theorem preserving_reverse (hβ : 0 ≤ β) (hc : CrossClosed D) :
    MeasurePreserving (reverse D) ((networkLaw hβ).toMeasure.restrict (paired D))
      ((networkLaw hβ).toMeasure.restrict (paired D)) := by
  refine ⟨measurable_reverse D,measure_ext ?_⟩
  intro S T A hm ha
  rw [Measure.map_apply (measurable_reverse D) hm,
    Measure.restrict_apply (measurable_reverse D hm),Measure.restrict_apply hm]
  exact (measureReal_eq_measureReal_iff).mp (law_preimage hβ hc ha)

end Loop

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
