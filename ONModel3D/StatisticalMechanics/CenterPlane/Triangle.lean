module

public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry

/-! The finite observation window and the two exterior neighbors at each
interior diagonal vertex in center-plane/diamond.md, lines 57–81. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

def vertex (k l : Fin 3) (a : Site) (r i : ℕ) : Site :=
  a + Pi.single l ((r : ℤ) - i) + Pi.single k (i : ℤ)

def across (k l : Fin 3) (a : Site) (r i : ℕ) : Site :=
  vertex k l a r i + Pi.single k 1

def triangle (k l : Fin 3) (a : Site) (r : ℕ) : Finset Site :=
  (Fintype.piFinset fun d : Fin 3 =>
    if d = k ∨ d = l then Finset.Icc 0 (r : ℤ) else Finset.Icc (a d - 1) (a d + 1)).filter
      fun x => x k + x l ≤ (r : ℤ)

variable {k l : Fin 3} {a x : Site} {r i : ℕ}

theorem mem_triangle :
    x ∈ triangle k l a r ↔ 0 ≤ x k ∧ 0 ≤ x l ∧ x k + x l ≤ (r : ℤ) ∧
      ∀ d : Fin 3, d ≠ k → d ≠ l → a d - 1 ≤ x d ∧ x d ≤ a d + 1 := by
  rw [triangle, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h, hr⟩
    have hk := h k
    have hl := h l
    simp at hk hl
    refine ⟨hk.1, hl.1, hr, fun d hdk hdl => ?_⟩
    simpa [hdk, hdl] using h d
  · rintro ⟨hk, hl, hr, h⟩
    refine ⟨fun d => ?_, hr⟩
    split
    · rename_i hd
      rw [Finset.mem_Icc]
      rcases hd with rfl | rfl <;> omega
    · rename_i hd
      exact Finset.mem_Icc.mpr (h d (fun h => hd (.inl h)) (fun h => hd (.inr h)))

theorem triangle_subset (k l : Fin 3) (a : Site) (r : ℕ) :
    (triangle k l a r : Set Site) ⊆ cap k l r ∩ cap l k r := by
  intro x hx
  obtain ⟨hk, hl, hr, _⟩ := mem_triangle.mp hx
  simp only [Set.mem_inter_iff, cap, wedge, plane, Set.mem_union, Set.mem_ofPred_eq,
    abs_of_nonneg hk, abs_of_nonneg hl]
  omega

theorem vertex_k (hkl : k ≠ l) (hak : a k = 0) (r i : ℕ) :
    vertex k l a r i k = (i : ℤ) := by
  simp [vertex, hkl, hak]

theorem vertex_l (hkl : k ≠ l) (hal : a l = 0) (r i : ℕ) :
    vertex k l a r i l = (r : ℤ) - i := by
  simp [vertex, hkl.symm, hal]

theorem vertex_other {d : Fin 3} (hdk : d ≠ k) (hdl : d ≠ l) (a : Site) (r i : ℕ) :
    vertex k l a r i d = a d := by
  simp [vertex, hdk, hdl]

theorem vertex_zero (k l : Fin 3) (a : Site) (r : ℕ) :
    vertex k l a r 0 = a + Pi.single l (r : ℤ) := by
  simp [vertex]

theorem vertex_last (k l : Fin 3) (a : Site) (r : ℕ) :
    vertex k l a r r = a + Pi.single k (r : ℤ) := by
  simp [vertex]

theorem vertex_injective (hkl : k ≠ l) (hak : a k = 0) (r : ℕ) :
    Function.Injective (vertex k l a r) := by
  intro m n he
  have h := congrFun he k
  rw [vertex_k hkl hak, vertex_k hkl hak] at h
  omega

theorem vertex_mem (hkl : k ≠ l) (hak : a k = 0) (hal : a l = 0) (hir : i ≤ r) :
    vertex k l a r i ∈ triangle k l a r := by
  rw [mem_triangle, vertex_k hkl hak, vertex_l hkl hal]
  refine ⟨by omega, by omega, by omega, fun d hdk hdl => ?_⟩
  rw [vertex_other hdk hdl]
  omega

theorem across_notMem (hkl : k ≠ l) (hak : a k = 0) (hal : a l = 0) (_hir : i < r) :
    across k l a r i ∉ triangle k l a r := by
  intro hx
  have h := (mem_triangle.mp hx).2.2.1
  simp only [across, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkl.symm,
    vertex_k hkl hak, vertex_l hkl hal] at h
  omega

theorem across_prev (k l : Fin 3) (a : Site) (r : ℕ) (hi : 0 < i) :
    across k l a r (i - 1) = vertex k l a r i + Pi.single l 1 := by
  funext d
  simp only [across, vertex, Pi.add_apply, Pi.single_apply]
  split_ifs <;> omega

theorem across_last (k l : Fin 3) (a : Site) (hr : 1 ≤ r) :
    across k l a r (r - 1) = vertex k l a r r + Pi.single l 1 :=
  across_prev k l a r hr

private theorem step_eq (x : Site) (s t : Fin 3) :
    x + Pi.single s 1 = x + Pi.single t 1 ↔ s = t := by
  constructor
  · intro h
    by_contra hst
    have he := congrFun (add_left_cancel h) s
    simp [hst] at he
  · rintro rfl
    rfl

theorem vertex_outside (hkl : k ≠ l) (hak : a k = 0) (hal : a l = 0)
    (hi : 0 < i) (hir : i < r) (t : Fin 3) :
    vertex k l a r i - Pi.single t 1 ∈ triangle k l a r ∧
    (vertex k l a r i + Pi.single t 1 ∈ triangle k l a r ↔ t ≠ k ∧ t ≠ l) ∧
    (vertex k l a r i + Pi.single t 1 = across k l a r i ↔ t = k) ∧
    (vertex k l a r i + Pi.single t 1 = across k l a r (i - 1) ↔ t = l) := by
  have hs (d : Fin 3) : 0 ≤ (Pi.single t 1 : Site) d ∧ (Pi.single t 1 : Site) d ≤ 1 := by
    rw [Pi.single_apply]
    split <;> omega
  refine ⟨?_, ?_, step_eq _ _ _, ?_⟩
  · simp only [mem_triangle, Pi.sub_apply, vertex_k hkl hak, vertex_l hkl hal]
    have hk := hs k
    have hl := hs l
    refine ⟨by omega, by omega, by omega, fun d hdk hdl => ?_⟩
    rw [vertex_other hdk hdl]
    have hd := hs d
    omega
  · constructor
    · intro hx
      constructor
      · rintro rfl
        exact across_notMem hkl hak hal hir hx
      · rintro rfl
        rw [← across_prev _ _ _ _ hi] at hx
        exact across_notMem hkl hak hal (by omega) hx
    · rintro ⟨htk, htl⟩
      simp only [mem_triangle, Pi.add_apply, vertex_k hkl hak, vertex_l hkl hal,
        Pi.single_eq_of_ne htk.symm, Pi.single_eq_of_ne htl.symm]
      refine ⟨by omega, by omega, by omega, fun d hdk hdl => ?_⟩
      rw [vertex_other hdk hdl]
      have hd := hs d
      omega
  · rw [across_prev _ _ _ _ hi]
    exact step_eq _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
