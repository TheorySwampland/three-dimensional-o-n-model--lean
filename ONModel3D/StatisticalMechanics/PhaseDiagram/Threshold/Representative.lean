module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Side

/-! Choose a lift of the exterior endpoint without introducing any
collision on the neighborhood of the cut. See continuity/cut.md, lines 85–125. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

theorem representative {L : Side} {S : Finset Site} (h0 : (0 : Site) ∈ S)
    (hp : Set.InjOn (project L) (neighborhood S : Set Site)) (y : Cube L)
    (hy : y ∉ S.image (project L)) :
    ∃ b : Site, project L b = y ∧ b ∉ S ∧
      Set.InjOn (project L) (↑(neighborhood S ∪ {0,b}) : Set Site) := by
  have hr : ∃ b : Site, project L b = y ∧
      Set.InjOn (project L) (insert b (neighborhood S : Set Site)) := by
    by_cases h : y ∈ project L '' (neighborhood S : Set Site)
    · obtain ⟨b, hb, rfl⟩ := h
      exact ⟨b, rfl, by simpa only [Set.insert_eq_of_mem hb] using hp⟩
    · obtain ⟨b, rfl⟩ := project_surjective L y
      have hb : b ∉ (neighborhood S : Set Site) := fun ht => h ⟨b,ht,rfl⟩
      exact ⟨b, rfl, (Set.injOn_insert hb).mpr ⟨hp,h⟩⟩
  obtain ⟨b, he, hi⟩ := hr
  refine ⟨b, he, fun hb => hy (Finset.mem_image.mpr ⟨b,hb,he⟩), hi.mono ?_⟩
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | rfl | rfl
  · exact .inr hx
  · exact .inr (subset_neighborhood S h0)
  · exact .inl rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
