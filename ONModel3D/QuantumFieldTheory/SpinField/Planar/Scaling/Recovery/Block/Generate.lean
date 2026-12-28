module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Probe
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! # A countable atom-free record for every region

The construction separates the restrictions of distributions to
compactly supported tests in the chosen region. It also applies to an
empty region, for which the zero test is available. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block

open Critical Filter MeasureTheory Set TopologicalSpace QFTInfra.Foundation
open OrderedPhase (field_sigmaCompactSpace)
open Strong.Magnetic (Window)

variable {D : Set (Point 2)}

theorem probes (D : Set (Point 2)) :
    ∃ I : Set (Window D), I.Countable ∧ ∀ ω η : Field 2,
      (∀ f ∈ I, ω f.val = η f.val) → ∀ g : (Window D), ω g.val = η g.val := by
  let U (g : (Window D)) := {p : Field 2 × Field 2 | p.1 g.val ≠ p.2 g.val}
  have ho (g : (Window D)) : IsOpen (U g) :=
    isOpen_ne_fun ((continuous_eval_const g.val).comp continuous_fst)
      ((continuous_eval_const g.val).comp continuous_snd)
  obtain ⟨I,hI,hU⟩ := (Recovery.cover (⋃ g, U g)).elim_countable_subcover U ho (Subset.rfl)
  refine ⟨I,hI,fun ω η he g => ?_⟩
  by_contra hn
  obtain ⟨f,hf⟩ := mem_iUnion.mp (hU (show (ω,η) ∈ ⋃ g, U g from mem_iUnion.mpr ⟨g,hn⟩))
  obtain ⟨hi,hne⟩ := mem_iUnion.mp hf
  exact hne (he f hi)

theorem factor {I : Set (Window D)} (hI : I.Countable)
    (h : ∀ ω η : Field 2, (∀ f ∈ I, ω f.val = η f.val) →
      ∀ g : (Window D), ω g.val = η g.val) (g : (Window D)) :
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

private theorem levels (μ : FieldLaw 2) (f : Window D) :
    ∃ u : ℕ → ℝ, DenseRange u ∧ ∀ i, μ.toMeasure {ω | ω f.val = u i} = 0 := by
  let A := {x : ℝ | 0 < μ.toMeasure {ω | ω f.val = x}}
  have hA : A.Countable := Measure.countable_meas_level_set_pos (μ := μ.toMeasure)
    (g := fun ω : Field 2 => ω f.val) (continuous_eval_const f.val).measurable
  obtain ⟨T,hT,h₁,h₂⟩ := exists_countable_dense_subset Aᶜ
  have hd : Dense T := by
    intro x
    have hx := hA.dense_compl ℝ x
    exact closure_minimal h₂ isClosed_closure hx
  obtain ⟨u,rfl⟩ := hT.exists_eq_range hd.nonempty
  refine ⟨u,hd,fun i => le_antisymm (not_lt.mp ?_) bot_le⟩
  exact h₁ (mem_range_self i)

theorem generates (D : Set (Point 2)) (μ : FieldLaw 2) : ∃ b : ℕ → Cut, Generates D μ b := by
  let : Nonempty (Window D) := ⟨⟨0,HasCompactSupport.zero,by simp⟩⟩
  obtain ⟨I,hI,he⟩ := probes D
  let := hI.to_subtype
  obtain ⟨p,hp⟩ := countable_iff_exists_subset_range.mp hI
  choose u hu hm using fun n => levels μ (p n)
  obtain ⟨v,hv⟩ := exists_surjective_nat (ℕ × ℕ)
  let b (n : ℕ) : Cut := ⟨(p (v n).1).val,u (v n).1 (v n).2⟩
  refine ⟨b,fun n => ⟨(p (v n).1).property,hm (v n).1 (v n).2⟩,fun f hf => ?_⟩
  obtain ⟨q,hq,h⟩ := factor hI he ⟨f,hf⟩
  let : MeasurableSpace (Field 2) := MeasurableSpace.comap (bits b) inferInstance
  have hx : Measurable[MeasurableSpace.comap (bits b) inferInstance]
      (fun ω : Field 2 => fun i : I => ω i.val.val) := by
    refine Measurable.of_eval fun i => ?_
    obtain ⟨k,hk⟩ := hp i.property
    refine Recovery.read b _ (hu k) fun j => ?_
    obtain ⟨n,hn⟩ := hv (k,j)
    exact ⟨n,by simp only [b,hn,hk]⟩
  obtain ⟨g,hg,heq⟩ := (hq.comp hx).exists_eq_measurable_comp
  exact ⟨g,hg,Filter.Eventually.of_forall fun ω => (congrFun heq ω).symm.trans (h ω)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block
end
