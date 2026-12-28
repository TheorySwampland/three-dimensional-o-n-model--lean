module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry

/-! Two separating walls around an arbitrary finite observation set.
The remote observation may be infinite. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut

open StatisticalMechanics
open Critical (mem_box_norm)

variable {U : Finset Site} {r t : ℕ} {x y : Site}

theorem neighborhood_thick (h : r + 1 ≤ t) : neighborhood (thick U r) ⊆ thick U t := by
  intro x hx
  obtain ⟨z, hz, he⟩ := near hx
  obtain ⟨u, hu, hd⟩ := mem_thick.mp hz
  refine mem_thick.mpr ⟨_, hu, (dist_triangle _ z _).trans ?_⟩
  have ht : (r:ℝ) + 1 ≤ t := by exact_mod_cast h
  linarith only [ht, he, hd]

theorem distance (hx : x ∈ U) (hy : y ∉ thick U r) : (r:ℝ) < dist x y := by
  rw [dist_comm]
  exact lt_of_not_ge fun h => hy (mem_thick.mpr ⟨_,hx,h⟩)

theorem boundary (n M : ℕ) (hn : 1 ≤ n) {A B : Set Site}
    (ha : A ⊆ (box (M*n) : Set Site)) (hb : ∀ x ∈ A, ∀ y ∈ B, 12*(n:ℝ) ≤ ‖x-y‖) :
    ∃ U D E : Finset Site,
      let H := neighborhood D \ D
      (U : Set Site) = A ∧ U ⊆ D ∧ D ⊆ E ∧ H ⊆ E ∧ B ⊆ (E : Set Site)ᶜ ∧
      U ⊆ box ((M+12)*n) ∧ H ⊆ box ((M+12)*n) ∧
      (∀ x ∈ U, ∀ y ∈ H, 4*(n:ℝ) ≤ ‖x-y‖) ∧
      (∀ x ∈ H, ∀ y ∈ neighborhood E \ E, 4*(n:ℝ) ≤ ‖x-y‖) := by
  let U := ((box (M*n)).finite_toSet.subset ha).toFinset
  have hu : (U : Set Site) = A := Set.Finite.coe_toFinset _
  rw [← hu] at ha hb
  let D := thick U (5*n)
  let E := thick U (10*n)
  have hi : U ⊆ D := fun x hx => mem_thick.mpr ⟨x, hx, by simp⟩
  have he : neighborhood D ⊆ E := neighborhood_thick (by omega)
  have hbox : E ⊆ box ((M+12)*n) := by
    intro x hx
    obtain ⟨u, hm, hd⟩ := mem_thick.mp hx
    have h₀ := mem_box_norm.mp (ha hm)
    rw [mem_box_norm, ← dist_zero_right]
    refine (dist_triangle _ u _).trans ?_
    rw [dist_zero_right]
    push_cast at hd h₀ ⊢
    linarith only [hd, h₀, Nat.cast_nonneg (α := ℝ) n]
  have hD := (subset_neighborhood D).trans he
  have hH : neighborhood D \ D ⊆ E := Finset.sdiff_subset.trans he
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨U, D, E, hu, hi, hD, hH, ?_, (hi.trans hD).trans hbox, hH.trans hbox, ?_, ?_⟩
  · intro y hy hm
    obtain ⟨u, h, hd⟩ := mem_thick.mp hm
    have hs := hb u h y hy
    rw [← dist_eq_norm, dist_comm] at hs
    push_cast at hd
    linarith only [hp, hs, hd]
  · intro x hx y hy
    have hd := distance hx (Finset.mem_sdiff.mp hy).2
    rw [← dist_eq_norm]
    push_cast at hd
    linarith only [hd, hp]
  intro x hx y hy
  have hh : x ∈ thick U (6*n) :=
    neighborhood_thick (r := 5*n) (by omega) (Finset.mem_sdiff.mp hx).1
  obtain ⟨u, hu', hx'⟩ := mem_thick.mp hh
  have hd := distance hu' (Finset.mem_sdiff.mp hy).2
  rw [← dist_eq_norm]
  rw [dist_comm] at hx'
  push_cast at hd hx'
  linarith only [hd, hx', dist_triangle u x y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact.Cut
end
