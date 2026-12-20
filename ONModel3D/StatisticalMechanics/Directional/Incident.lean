module

public import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! Reindex the incident bonds by neighbors when deleting a site,
ising-ii/random.md, lines 95–112. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

def mate (x : Site) (e : Site × Fin 3) : Site :=
  if e.1 = x then target e else e.1

theorem incident_ends {x : Site} {e : Site × Fin 3} (h : e ∈ incidentBonds {x}) :
    (e.1 = x ∧ target e = mate x e) ∨ (e.1 = mate x e ∧ target e = x) := by
  simp only [mem_incident, Finset.mem_singleton] at h
  by_cases he : e.1 = x
  · exact .inl ⟨he, (ite_eq_left he).symm⟩
  · exact .inr ⟨(ite_eq_right he).symm, h.resolve_left he⟩

theorem mate_mem {x : Site} {e : Site × Fin 3} (h : e ∈ incidentBonds {x}) :
    mate x e ∈ adjacent x :=
  mem_adjacent_iff.mpr ⟨e, incident_ends h⟩

theorem mate_injOn (x : Site) :
    Set.InjOn (mate x) (incidentBonds {x} : Set (Site × Fin 3)) := by
  intro e he f hf h
  have ha := incident_ends he
  rw [h] at ha
  exact bond_unique ha (incident_ends hf)

theorem sum_incident (x : Site) (f : Site → ℝ) :
    ∑ e ∈ incidentBonds {x}, f (mate x e) = ∑ y ∈ adjacent x, f y := by
  refine Finset.sum_bij (fun e _ => mate x e) (fun _ h => mate_mem h)
    (fun _ he _ hf h => mate_injOn x he hf h) ?_ (fun _ _ => rfl)
  intro y hy
  have hn : y ≠ x := fun h => not_adjacent x (h ▸ hy)
  obtain ⟨e, he⟩ := mem_adjacent_iff.mp hy
  refine ⟨e, ?_, ?_⟩
  · rw [mem_incident, Finset.mem_singleton, Finset.mem_singleton]
    exact he.imp And.left And.right
  · rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [mate, ha, hb, hn]

theorem incident_erase {U : Finset Site} {x : Site} (hx : x ∈ U) :
    incidentBonds (U.erase x) = (incidentBonds U \ incidentBonds {x}) ∪
      (incidentBonds {x}).filter (fun e => mate x e ∈ U) := by
  ext e
  by_cases he : e ∈ incidentBonds {x}
  · have hu : e ∈ incidentBonds U := incident_mono (Finset.singleton_subset_iff.mpr hx) he
    have hn : mate x e ≠ x := by
      intro h
      have hm := mate_mem he
      rw [h] at hm
      exact not_adjacent x hm
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, he, hu, not_true_eq_false,
      true_and, false_or, mem_incident (Λ := U.erase x)]
    rcases incident_ends he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp [Finset.mem_erase, ha, hb, hn]
  · simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, he, not_false_eq_true,
      and_true, false_and, or_false]
    simp only [mem_incident, Finset.mem_singleton, Finset.mem_erase] at he ⊢
    tauto

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
