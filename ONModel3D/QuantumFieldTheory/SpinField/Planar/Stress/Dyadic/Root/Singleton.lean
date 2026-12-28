module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Palm

/-! A plan with at most one active label in the origin cell. Counting
that label is just restriction to the event that it is present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


variable {Ω I Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace Ξ]
    [Countable I] [MeasurableSingletonClass I] {μ : Measure Ω} {S : Ω → Finset I}
    {B : Set Ω} {record : Ω × I → Ξ}

open scoped Classical in
theorem counted_singleton (i : I) (hs : MeasurableSet (hits S)) (hb : MeasurableSet B)
    (he : ∀ᵐ ω ∂μ, S ω = if ω ∈ B then {i} else ∅) (hm : Measurable record) :
    (counted μ S).map record = (μ.restrict B).map (fun ω => record (ω,i)) := by
  classical
  ext A hA
  have hm' : Measurable (fun ω => record (ω,i)) := hm.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hm hA, counted, Measure.restrict_apply (hm hA),
    Measure.prod_apply ((hm hA).inter hs), Measure.map_apply hm' hA,
    Measure.restrict_apply (hm' hA), ← lintegral_indicator_one ((hm' hA).inter hb)]
  refine lintegral_congr_ae ?_
  filter_upwards [he] with ω hω
  let T := (fun j => (ω,j)) ⁻¹' (record ⁻¹' A ∩ hits S)
  change Measure.count T = _
  by_cases h : record (ω,i) ∈ A ∧ ω ∈ B
  · have ht : T = {i} := by
      ext j
      change record (ω,j) ∈ A ∧ j ∈ S ω ↔ j = i
      simp only [hω,ite_eq_left h.2,Finset.mem_singleton]
      exact ⟨And.right,fun hj => ⟨hj.symm ▸ h.1,hj⟩⟩
    rw [ht,Measure.count_singleton,Set.indicator_of_mem]
    · rfl
    · exact h
  · have ht : T = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun j hj => ?_
      change record (ω,j) ∈ A ∧ j ∈ S ω at hj
      by_cases hω' : ω ∈ B
      · rw [hω,ite_eq_left hω',Finset.mem_singleton] at hj
        exact h ⟨hj.2 ▸ hj.1,hω'⟩
      · simp only [hω,ite_eq_right hω',Finset.notMem_empty,and_false] at hj
    rw [ht,measure_empty,Set.indicator_of_notMem]
    exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
