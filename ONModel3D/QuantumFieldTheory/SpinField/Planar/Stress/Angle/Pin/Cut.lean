module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Cylinder

/-! A coordinate cut creates exactly one bond of field at each site on
the cut face, provided the immediate neighbour on the other side was present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin

variable {D : Finset Site} {l u : ℤ}

def above (D : Finset Site) (l : ℤ) : Finset Site := D.filter fun x => l ≤ x 0

def below (D : Finset Site) (u : ℤ) : Finset Site := D.filter fun x => x 0 ≤ u

theorem mem_above {x : Site} : x ∈ above D l ↔ x ∈ D ∧ l ≤ x 0 := Finset.mem_filter

theorem mem_below {x : Site} : x ∈ below D u ↔ x ∈ D ∧ x 0 ≤ u := Finset.mem_filter

theorem boundary_above
    (h : ∀ x ∈ D, x 0 = l → x - Pi.single 0 1 ∈ D) :
    boundary D (above D l) = sliceField (above D l) l := by
  funext x
  obtain ⟨hx, hl⟩ := mem_above.mp x.property
  have hs (y : Site) : y ∈ D \ above D l ↔ y ∈ D ∧ y 0 < l := by
    by_cases hy : y ∈ D <;> simp [mem_above, hy]
  rw [boundary, Finset.sum_eq_single (0 : Fin 3)]
  · have hm : x.val - Pi.single 0 1 ∈ D \ above D l ↔ x.val 0 = l := by
      rw [hs, Pi.sub_apply, Pi.single_eq_same]
      exact ⟨fun hm => by omega, fun he => ⟨h _ hx he, by omega⟩⟩
    have hp : x.val + Pi.single 0 1 ∉ D \ above D l := by
      rw [hs, Pi.add_apply, Pi.single_eq_same]
      omega
    simp only [hm, hp, ite_false, zero_add, sliceField]
  · intro i _ hi
    simp [hs, Pi.single_eq_of_ne hi.symm, not_lt_of_ge hl]
  · simp

theorem boundary_below
    (h : ∀ x ∈ D, x 0 = u → x + Pi.single 0 1 ∈ D) :
    boundary D (below D u) = sliceField (below D u) u := by
  funext x
  obtain ⟨hx, hu⟩ := mem_below.mp x.property
  have hs (y : Site) : y ∈ D \ below D u ↔ y ∈ D ∧ u < y 0 := by
    by_cases hy : y ∈ D <;> simp [mem_below, hy]
  rw [boundary, Finset.sum_eq_single (0 : Fin 3)]
  · have hp : x.val + Pi.single 0 1 ∈ D \ below D u ↔ x.val 0 = u := by
      rw [hs, Pi.add_apply, Pi.single_eq_same]
      exact ⟨fun hp => by omega, fun he => ⟨h _ hx he, by omega⟩⟩
    have hm : x.val - Pi.single 0 1 ∉ D \ below D u := by
      rw [hs, Pi.sub_apply, Pi.single_eq_same]
      omega
    simp only [hp, hm, ite_false, add_zero, sliceField]
  · intro i _ hi
    simp [hs, Pi.single_eq_of_ne hi.symm, not_lt_of_ge hu]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle.Pin
end
