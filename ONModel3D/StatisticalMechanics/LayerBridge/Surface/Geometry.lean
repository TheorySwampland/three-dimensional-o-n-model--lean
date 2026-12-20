module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Panel

/-! Six disjoint slabs with direction-dependent thickness, and their
central squares on the cube boundary, os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open LayerChain Prism PhaseDiagram.Pressure

variable {r : Fin 3 → ℕ} {b L : ℕ}

theorem panel_center (L b : ℕ) (r : Fin 3 → ℕ) (i : Side) :
    (panel L b r i).center = level i.1 (face i.1 (L-b)) (position L i) := by
  simp only [Panel.center, Panel.base, panel]
  congr 1
  omega

private theorem lateral_bound {x : Site} {k j : Fin 3} {n : ℕ}
    (hx : x - Pi.single k (x k) ∈ face k n) (hj : j ≠ k) :
    -(n : ℤ) ≤ x j ∧ x j ≤ n := by
  have h := (box_mem_iff _ _).mp (Finset.mem_filter.mp hx).1 j
  simpa only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero] using h

private theorem slab_bounds {x : Site} {i : Side} (hx : x ∈ (panel L b r i).slab) :
    (position L i - 1 - r i.1 ≤ x i.1 ∧ x i.1 ≤ position L i + 1 + r i.1) ∧
      ∀ j, j ≠ i.1 → -((L-b : ℕ) : ℤ) ≤ x j ∧ x j ≤ ((L-b : ℕ) : ℤ) := by
  simp only [Panel.slab, Panel.base, panel, mem_column_iff (face_flat _ _)] at hx
  exact ⟨⟨hx.1, by omega⟩, fun _ hj => lateral_bound hx.2.2 hj⟩

theorem disjoint_slabs (hb : ∀ k, r k + 2 ≤ b) (hL : b ≤ L) :
    Pairwise (fun i j => Disjoint (panel L b r i).slab (panel L b r j).slab) := by
  rintro ⟨k,u⟩ ⟨j,v⟩ hne
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have h := (slab_bounds hx).1
  have hk := hb k
  by_cases hj : k = j
  · subst j
    have h' := (slab_bounds hy).1
    cases u <;> cases v <;> simp [position] at hne h h' <;> omega
  · have h' := (slab_bounds hy).2 k hj
    cases u <;> simp [position] at h <;> omega

theorem retained_subset (hL : 0 < L) (b : ℕ) (r : Fin 3 → ℕ) :
    retained L b r ⊆ boundary L := by
  intro x hx
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
  rw [panel_center, mem_level_iff (face_flat _ _)] at hi
  have ht : x i.1 = (L : ℤ) ∨ x i.1 = -(L : ℤ) := by
    rw [hi.1, position]
    split <;> simp
  rw [boundary, Finset.mem_sdiff, box_mem_iff, box_mem_iff]
  constructor
  · intro j
    by_cases hj : j = i.1
    · subst j
      omega
    · have := lateral_bound hi.2 hj
      omega
  · intro h
    have := h i.1
    omega

theorem boundary_subset (hL : 0 < L) :
    boundary L ⊆ Finset.univ.biUnion (fun i : Side => level i.1 (face i.1 L) (position L i)) := by
  intro x hx
  rw [boundary, Finset.mem_sdiff, box_mem_iff, box_mem_iff] at hx
  obtain ⟨h, hh⟩ := hx
  obtain ⟨k,hk⟩ := not_forall.mp hh
  have hside : ∃ u : Bool, x k = position L (k,u) := by
    have := h k
    by_cases ht : x k = (L : ℤ)
    · exact ⟨true, ht⟩
    · exact ⟨false, show x k = -(L : ℤ) by omega⟩
  obtain ⟨u, hu⟩ := hside
  refine Finset.mem_biUnion.mpr ⟨(k,u), Finset.mem_univ _, ?_⟩
  refine (mem_level_iff (face_flat k L)).mpr ⟨hu, Finset.mem_filter.mpr ⟨?_, by simp⟩⟩
  refine (box_mem_iff _ _).mpr fun j => ?_
  by_cases hj : j = k
  · subst j
    simp
  · simpa only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero] using h j

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
