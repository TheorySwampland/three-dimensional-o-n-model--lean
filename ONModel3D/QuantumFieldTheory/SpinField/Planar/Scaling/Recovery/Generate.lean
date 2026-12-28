module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Probe
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Pick all magnetic comparisons before taking a mesh limit. Levels
avoid every atom of the corresponding real reading under the given law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery

open Critical Filter MeasureTheory Set TopologicalSpace

private theorem levels (μ : FieldLaw 2) (f : Probe) :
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

private theorem read (b : ℕ → Cut) (f : SpinTest 2) {u : ℕ → ℝ} (hu : DenseRange u)
    (hb : ∀ i, ∃ n, b n = ⟨f,u i⟩) :
    Measurable[MeasurableSpace.comap (bits b) inferInstance] (fun ω : Field 2 => ω f) := by
  let : MeasurableSpace (Field 2) := MeasurableSpace.comap (bits b) inferInstance
  refine measurable_of_Iio (mδ := MeasurableSpace.comap (bits b) inferInstance) fun x => ?_
  have he : (fun ω : Field 2 => ω f) ⁻¹' Iio x =
      ⋃ i : {i // u i < x}, {ω : Field 2 | ω f < u i.val} := by
    ext ω
    constructor
    · intro h
      obtain ⟨i,hi,hx⟩ := hu.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr h)
      exact mem_iUnion.mpr ⟨⟨i,hx⟩,hi⟩
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact lt_trans hi i.property
  rw [he]
  refine MeasurableSet.iUnion fun i => ?_
  obtain ⟨n,hn⟩ := hb i.val
  refine ⟨(fun t : ℕ → Bool => t n) ⁻¹' ({true} : Set Bool),
    (measurable_pi_apply (X := fun _ : ℕ => Bool) n) (measurableSet_singleton true),?_⟩
  ext ω
  simp [bits,hn]

theorem generates (μ : FieldLaw 2) : ∃ b : ℕ → Cut, Generates μ b := by
  let : Nonempty Probe := ⟨⟨0,HasCompactSupport.zero,by simp⟩⟩
  obtain ⟨I,hI,he⟩ := probes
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
    refine read b _ (hu k) fun j => ?_
    obtain ⟨n,hn⟩ := hv (k,j)
    exact ⟨n,by simp only [b,hn,hk]⟩
  obtain ⟨g,hg,heq⟩ := (hq.comp hx).exists_eq_measurable_comp
  exact ⟨g,hg,Filter.Eventually.of_forall fun ω => (congrFun heq ω).symm.trans (h ω)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery
