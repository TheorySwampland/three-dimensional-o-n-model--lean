module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! A single countable family of magnetic tests separates all
restrictions to the open cube. The construction is independent
of the law and uses compact pieces of the field space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery

open Critical Filter MeasureTheory Set TopologicalSpace
open OrderedPhase (field_sigmaCompactSpace continuous_fieldCoordinates fieldCoordinates_injective)

abbrev Probe := {f : SpinTest 2 // Inside f}

private theorem cover (A : Set (Field 2 × Field 2)) : IsLindelof A := by
  let := field_sigmaCompactSpace 2
  obtain ⟨K,hK,hcov⟩ := (isSigmaCompact_univ : IsSigmaCompact (univ : Set (Field 2 × Field 2)))
  have h (i : ℕ) : IsLindelof (A ∩ K i) := by
    let := isCompact_iff_compactSpace.mp (hK i)
    have hc := continuous_fieldCoordinates (N := 2)
    have hj := fieldCoordinates_injective (N := 2)
    have he := ((hc.prodMap hc).comp (continuous_subtypeVal (p := (· ∈ K i)))).isClosedEmbedding
      ((hj.prodMap hj).comp Subtype.val_injective)
    let := he.isEmbedding.secondCountableTopology
    have hf := (HereditarilyLindelofSpace.isLindelof
      ((Subtype.val : ↥(K i) → _) ⁻¹' A)).image continuous_subtypeVal
    rwa [image_preimage_eq_inter_range,Subtype.range_coe] at hf
  have hh := isLindelof_iUnion h
  rwa [← inter_iUnion, hcov, inter_univ] at hh

theorem probes :
    ∃ I : Set Probe, I.Countable ∧ ∀ ω η : Field 2,
      (∀ f ∈ I, ω f.val = η f.val) → ∀ g : Probe, ω g.val = η g.val := by
  let U (g : Probe) := {p : Field 2 × Field 2 | p.1 g.val ≠ p.2 g.val}
  have ho (g : Probe) : IsOpen (U g) :=
    isOpen_ne_fun ((continuous_eval_const g.val).comp continuous_fst)
      ((continuous_eval_const g.val).comp continuous_snd)
  obtain ⟨I,hI,hU⟩ := (cover (⋃ g, U g)).elim_countable_subcover U ho (Subset.rfl)
  refine ⟨I,hI,fun ω η he g => ?_⟩
  by_contra hn
  obtain ⟨f,hf⟩ := mem_iUnion.mp (hU (show (ω,η) ∈ ⋃ g, U g from mem_iUnion.mpr ⟨g,hn⟩))
  obtain ⟨hi,hne⟩ := mem_iUnion.mp hf
  exact hne (he f hi)

theorem factor {I : Set Probe} (hI : I.Countable)
    (h : ∀ ω η : Field 2, (∀ f ∈ I, ω f.val = η f.val) →
      ∀ g : Probe, ω g.val = η g.val) (g : Probe) :
    ∃ q : (I → ℝ) → ℝ, Measurable q ∧ ∀ ω : Field 2,
      q (fun i : I => ω i.val.val) = ω g.val := by
  let := hI.to_subtype
  let read (ω : Field 2) (i : I) := ω i.val.val
  have hc : Continuous read := continuous_pi fun i => continuous_eval_const i.val.val
  have he : Measurable[MeasurableSpace.comap read inferInstance] (fun ω : Field 2 => ω g.val) := by
    let : MeasurableSpace (Field 2) := MeasurableSpace.comap read inferInstance
    refine measurable_of_isClosed fun E hE => ?_
    let A := (fun ω : Field 2 => ω g.val) ⁻¹' E
    have hσ := (field_sigmaCompactSpace 2).isSigmaCompact_univ.of_isClosed_subset
      (hE.preimage (continuous_eval_const g.val)) (subset_univ _)
    change IsSigmaCompact A at hσ
    refine ⟨read '' A,?_,?_⟩
    · obtain ⟨K,hK,hcov⟩ := hσ.image hc
      rw [← hcov]
      exact MeasurableSet.iUnion fun n => (hK n).measurableSet
    · change read ⁻¹' (read '' A) = A
      refine Subset.antisymm ?_ (subset_preimage_image ..)
      rintro ω ⟨η,hη,hread⟩
      change ω g.val ∈ E
      rw [← h η ω (fun f hf => congrFun hread ⟨f,hf⟩) g]
      exact hη
  obtain ⟨q,hq,heq⟩ := he.exists_eq_measurable_comp
  exact ⟨q,hq,fun ω => (congrFun heq ω).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery
