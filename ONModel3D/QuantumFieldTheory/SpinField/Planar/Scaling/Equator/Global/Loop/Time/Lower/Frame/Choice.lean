module

public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Topology.Maps.Proper.Basic

/-! Borel choice of the phase table through a compact space of parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set TopologicalSpace

private theorem cantor_choice {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (S : Set (X × ↥cantorSet)) (hs : IsClosed S) :
    ∃ f : X → ↥cantorSet, Measurable f ∧ ∀ x, (∃ y, (x,y) ∈ S) → (x,f x) ∈ S := by
  let : CompactSpace ↥cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let z : ↥cantorSet := ⟨0,zero_mem_cantorSet⟩
  let T (x : X) := {t : ↥cantorSet | (x,t) ∈ S}
  have hc (x : X) : IsCompact (T x) :=
    (hs.preimage (continuous_const.prodMk continuous_id)).isCompact
  have hex (x : X) : ∃ t, ((T x).Nonempty → IsLeast (T x) t) ∧
      (¬(T x).Nonempty → t = z) := by
    by_cases h : (T x).Nonempty
    · obtain ⟨y,hy⟩ := (hc x).exists_isLeast h
      exact ⟨y,fun _ => hy,fun hn => (hn h).elim⟩
    · exact ⟨z,fun hp => (h hp).elim,fun _ => rfl⟩
  choose f hf hzero using hex
  refine ⟨f,?_,fun x h => (hf x h).1⟩
  have hreal : Measurable (fun x => (f x).val) := by
    apply measurable_of_Iic
    intro t
    let V : Set (X × ↥cantorSet) := S ∩ {p | p.2.val ≤ t}
    have hv : IsClosed V := hs.inter (isClosed_le
      (continuous_subtypeVal.comp continuous_snd) continuous_const)
    have heq : (fun x => (f x).val) ⁻¹' Iic t =
        Prod.fst '' V ∪ (Prod.fst '' S)ᶜ ∩ {_x : X | z.val ≤ t} := by
      ext x
      have mem : x ∈ Prod.fst '' S ↔ (T x).Nonempty := by
        constructor
        · rintro ⟨⟨a,b⟩,h,rfl⟩
          exact ⟨b,h⟩
        · rintro ⟨a,ha⟩
          exact ⟨(x,a),ha,rfl⟩
      constructor
      · intro hx
        by_cases h : (T x).Nonempty
        · exact Or.inl ⟨(x,f x),⟨(hf x h).1,hx⟩,rfl⟩
        · exact Or.inr ⟨mt mem.mp h, (hzero x h) ▸ (show (f x).val ≤ t from hx)⟩
      · rintro (⟨⟨a,b⟩,⟨hs',hb⟩,rfl⟩|⟨hn,hz⟩)
        · exact le_trans (show (f a).val ≤ b.val from (hf a ⟨b,hs'⟩).2 hs') hb
        · change (f x).val ≤ t
          rw [hzero x (mt mem.mpr hn)]
          exact hz
    rw [heq]
    exact (isClosedMap_fst_of_compactSpace _ hv).measurableSet.union
      ((isClosedMap_fst_of_compactSpace _ hs).measurableSet.compl.inter (MeasurableSet.const _))
  exact hreal.subtype_mk

/-- For a closed family of compact metric constraints, choose the first
Cantor parameter meeting the constraint whenever there is one. -/
theorem compact_choice {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] [MetrizableSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y] (S : Set (X × Y)) (hs : IsClosed S) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, (∃ y, (x,y) ∈ S) → (x,f x) ∈ S := by
  let := metrizableSpaceMetric Y
  obtain ⟨g,hg,hsur⟩ := exists_nat_bool_continuous_surjective_of_compact Y
  let p : ↥cantorSet → Y := g ∘ cantorSetHomeomorphNatToBool
  have hc : Continuous p := hg.comp cantorSetHomeomorphNatToBool.continuous
  have hp : Function.Surjective p := hsur.comp cantorSetHomeomorphNatToBool.surjective
  obtain ⟨f,hf,hs'⟩ := cantor_choice _ (hs.preimage (continuous_fst.prodMk (hc.comp continuous_snd)))
  refine ⟨p ∘ f,hc.measurable.comp hf,?_⟩
  rintro x ⟨y,hy⟩
  obtain ⟨z,rfl⟩ := hp y
  exact hs' x ⟨z,hy⟩

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
