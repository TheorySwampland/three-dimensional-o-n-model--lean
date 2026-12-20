module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Tail
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Translation of the periodic tail in the cut estimate,
continuity/cut.md, lines 115–125. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

theorem outside_anti (L : Side) : Antitone (outside L) := by
  have hm : Monotone box := monotone_nat_of_le_succ Pressure.box_succ
  intro m n h
  exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.image_mono _ (hm h))

theorem translated_outside {L : Side} {m r : ℕ} {x : Site} {y : Cube L}
    (hx : x ∈ box r) (hy : y ∈ outside L (m+r)) :
    project L x - y ∈ outside L m := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro h
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
  refine (Finset.mem_sdiff.mp hy).2 (Finset.mem_image.mpr ⟨x-z, ?_, ?_⟩)
  · refine (Pressure.box_mem_iff _ _).mpr fun j => ?_
    have h₁ := (Pressure.box_mem_iff _ _).mp hx j
    have h₂ := (Pressure.box_mem_iff _ _).mp hz j
    rw [Pi.sub_apply]
    omega
  · rw [map_sub, he, sub_sub_cancel]

theorem translated_tail (N : ℕ+) {β : ℝ} (hb : 0 ≤ β) (L : Side) (m : ℕ)
    {r : ℕ} {x : Site} (hx : x ∈ box r) :
    (∑ y ∈ outside L (m+r), pair N β (project L) 0 (project L x - y)) ≤ tail N β L m := by
  let f (y : Cube L) := project L x - y
  have hf : Function.Involutive f := fun _ => sub_sub_cancel _ _
  have hs : (outside L (m+r)).image f ⊆ outside L m := by
    exact Finset.image_subset_iff.mpr fun _ hy => translated_outside hx hy
  exact Finset.sum_le_sum_of_injOn f hf.injective.injOn hs (fun _ _ => le_rfl)
    (fun y _ _ => pair_nonneg N hb L y)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
