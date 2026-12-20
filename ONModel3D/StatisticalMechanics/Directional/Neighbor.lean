module

public import ONModel3D.StatisticalMechanics.FiniteDLR

/-! The six lattice neighbors and their unique bonds in the self-avoiding
path expansion, ising-ii/random.md, lines 58 and 95–112. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

def adjacent (x : Site) : Finset Site :=
  (Finset.univ.image fun i : Fin 3 => x + Pi.single i 1) ∪
  (Finset.univ.image fun i : Fin 3 => x - Pi.single i 1)

theorem mem_adjacent {x y : Site} :
    y ∈ adjacent x ↔ ∃ i : Fin 3, y = x + Pi.single i 1 ∨ y = x - Pi.single i 1 := by
  simp [adjacent, exists_or, eq_comm]

theorem adjacent_symm {x y : Site} (h : y ∈ adjacent x) : x ∈ adjacent y := by
  obtain ⟨i, rfl | rfl⟩ := mem_adjacent.mp h
  · exact mem_adjacent.mpr ⟨i, .inr (add_sub_cancel_right _ _).symm⟩
  · exact mem_adjacent.mpr ⟨i, .inl (sub_add_cancel _ _).symm⟩

theorem not_adjacent (x : Site) : x ∉ adjacent x := by
  intro h
  obtain ⟨i, h | h⟩ := mem_adjacent.mp h <;> have := congrFun h i <;> simp at this
  omega

theorem card_adjacent (x : Site) : (adjacent x).card ≤ 6 := by
  refine (Finset.card_union_le _ _).trans
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  simp

theorem mem_adjacent_iff {x y : Site} : y ∈ adjacent x ↔
    ∃ e : Site × Fin 3, (e.1 = x ∧ target e = y) ∨ (e.1 = y ∧ target e = x) := by
  rw [mem_adjacent]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨(x,i), .inl ⟨rfl, rfl⟩⟩
    · exact ⟨(x - Pi.single i 1,i), .inr ⟨rfl, sub_add_cancel _ _⟩⟩
  · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨e.2, .inl rfl⟩
    · exact ⟨e.2, .inr (add_sub_cancel_right _ _).symm⟩

private theorem bond_eq {e f : Site × Fin 3} (hs : e.1 = f.1) (ht : target e = target f) :
    e = f := by
  refine Prod.ext hs ?_
  by_contra hn
  have h := congrFun ht e.2
  simp [target, hs, hn] at h

private theorem no_reverse {e f : Site × Fin 3} (hs : e.1 = target f) (ht : target e = f.1) :
    False := by
  rw [target, ← ht] at hs
  have h := congrFun hs e.2
  simp only [target, Pi.add_apply, Pi.single_eq_same, Pi.single_apply] at h
  split at h <;> omega

theorem bond_unique {x y : Site} {e f : Site × Fin 3}
    (he : (e.1 = x ∧ target e = y) ∨ (e.1 = y ∧ target e = x))
    (hf : (f.1 = x ∧ target f = y) ∨ (f.1 = y ∧ target f = x)) : e = f := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hf with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact (bond_eq hs ht).symm
  · exact (no_reverse hs ht).elim
  · exact (no_reverse hs ht).elim
  · exact (bond_eq hs ht).symm

theorem existsUnique_bond {x y : Site} (h : y ∈ adjacent x) :
    ∃! e : Site × Fin 3, (e.1 = x ∧ target e = y) ∨ (e.1 = y ∧ target e = x) := by
  obtain ⟨e, he⟩ := mem_adjacent_iff.mp h
  exact ⟨e, he, fun _ hf => bond_unique hf he⟩

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
