module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Ray
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! One of the ten rays from the ends of a bond is cheap for a nonnegative cost
with a bounded total. The end is chosen first and the ray afterwards,
continuity/span.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical

/-- The five directions at one end which do not point at the other end. -/
theorem five_directions (a : Fin 3 × Bool) : (Finset.univ.erase a).card = 5 := by
  simp

/-- The end of a bond with its five rays of a given length. -/
def spokes (u : Site) (a : Fin 3 × Bool) (L : ℕ) : Finset Site :=
  insert u ((Finset.univ.erase a ×ˢ Finset.Icc 1 L).image fun q => ray u q.1 q.2)

theorem ray_injective (u : Site) (d : Fin 3 × Bool) : Function.Injective (ray u d) := by
  intro s t h
  have := congrFun h d.1
  cases hd : d.2 <;> simp [ray, axis, hd] at this <;> exact this

theorem spokes_sum (T : Site → ℝ) (u : Site) (a : Fin 3 × Bool) (L : ℕ) : ∑ z ∈ spokes u a L, T z =
    T u + ∑ d ∈ Finset.univ.erase a, ∑ t ∈ Finset.Icc 1 L, T (ray u d t) := by
  rw [spokes, Finset.sum_insert, Finset.sum_image, Finset.sum_product]
  · rintro ⟨d, s⟩ hs ⟨e, t⟩ _ h
    have hs := (Finset.mem_Icc.mp (Finset.mem_product.mp hs).2).1
    by_cases hde : d = e
    · subst hde
      exact Prod.ext rfl (ray_injective u d h)
    · exact (ray_disjoint hde hs h).elim
  · intro h
    obtain ⟨⟨d, s⟩, hs, h⟩ := Finset.mem_image.mp h
    have hs := (Finset.mem_Icc.mp (Finset.mem_product.mp hs).2).1
    have h := ray_injective u d (h.trans (ray_zero u d).symm)
    omega

theorem spokes_disjoint (u : Site) (a : Fin 3 × Bool) (L : ℕ) :
    Disjoint (spokes u a L) (spokes (ray u a 1) (opposite a) L) := by
  have hmem {w z : Site} {b : Fin 3 × Bool} (h : z ∈ spokes w b L) :
      ∃ d ≠ b, ∃ t, z = ray w d t := by
    rcases Finset.mem_insert.mp h with rfl | h
    · obtain ⟨d, hd⟩ := exists_ne b
      exact ⟨d, hd, 0, (ray_zero z d).symm⟩
    · obtain ⟨⟨d, t⟩, hd, h⟩ := Finset.mem_image.mp h
      exact ⟨d, Finset.ne_of_mem_erase (Finset.mem_product.mp hd).1, t, h.symm⟩
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨d, hd, s, rfl⟩ := hmem hz
  obtain ⟨e, he, t, h⟩ := hmem hz'
  exact ray_disjoint_ends hd he s t h

/-- One end of a bond and one of its five rays share at most half of the total
cost, with the ray at most a fifth of the ray costs at this end. -/
theorem cheap_ray {T : Site → ℝ} (hT : ∀ z, 0 ≤ T z) {B : Finset Site} {Θ : ℝ} (u : Site)
    (a : Fin 3 × Bool) (L : ℕ) (h₁ : spokes u a L ⊆ B) (h₂ : spokes (ray u a 1) (opposite a) L ⊆ B)
    (h : ∑ z ∈ B, T z ≤ Θ) :
    ∃ w b, (w = u ∧ b = a ∨ w = ray u a 1 ∧ b = opposite a) ∧ ∃ d ≠ b, ∃ S, 0 ≤ S ∧ T w + S ≤ Θ/2 ∧
      ∑ t ∈ Finset.Icc 1 L, T (ray w d t) ≤ S/5 := by
  have hsum : ∑ z ∈ spokes u a L, T z + ∑ z ∈ spokes (ray u a 1) (opposite a) L, T z ≤ Θ := by
    rw [← Finset.sum_union (spokes_disjoint u a L)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset h₁ h₂)
      fun z _ _ => hT z).trans h
  have pick (w : Site) (b : Fin 3 × Bool) (hw : ∑ z ∈ spokes w b L, T z ≤ Θ/2) :
      ∃ d ≠ b, ∃ S, 0 ≤ S ∧ T w + S ≤ Θ/2 ∧ ∑ t ∈ Finset.Icc 1 L, T (ray w d t) ≤ S/5 := by
    rw [spokes_sum] at hw
    let S := ∑ d ∈ Finset.univ.erase b, ∑ t ∈ Finset.Icc 1 L, T (ray w d t)
    have hne : (Finset.univ.erase b).Nonempty := by
      rw [← Finset.card_pos, five_directions]
      norm_num
    obtain ⟨d, hd, hdS⟩ := Finset.exists_le_of_sum_le hne (f := fun d =>
      ∑ t ∈ Finset.Icc 1 L, T (ray w d t)) (g := fun _ => S/5) (by
        rw [Finset.sum_const, five_directions, nsmul_eq_mul]
        push_cast
        linarith)
    exact ⟨d, Finset.ne_of_mem_erase hd, S, Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => hT _, hw, hdS⟩
  rcases le_total (∑ z ∈ spokes u a L, T z) (∑ z ∈ spokes (ray u a 1) (opposite a) L, T z) with hle | hle
  · exact ⟨u, a, .inl ⟨rfl, rfl⟩, pick u a (by linarith)⟩
  · exact ⟨_, _, .inr ⟨rfl, rfl⟩, pick _ _ (by linarith)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
