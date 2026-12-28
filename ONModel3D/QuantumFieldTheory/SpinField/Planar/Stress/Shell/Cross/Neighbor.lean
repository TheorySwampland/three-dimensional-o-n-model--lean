module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Slab

/-!
# One-step geometry in a short square arm
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

namespace Cross

open Slide (Arm coord)

variable {u w a b d e s : ℕ} {x y : Site} {i j : Arm}

theorem target_step (z : Site × Fin 3) (i : Arm) :
    coord i z.1 - 1 ≤ coord i (target z) ∧ coord i (target z) ≤ coord i z.1 + 1 := by
  simp only [target, coord, Pi.add_apply, Pi.single_apply]
  split_ifs <;> omega

theorem neighbor_step {D : Finset Site} (hx : x ∈ neighborhood D) (i : Arm) :
    ∃ y ∈ D, coord i y - 1 ≤ coord i x ∧ coord i x ≤ coord i y + 1 := by
  rcases Finset.mem_union.mp hx with h | h
  · exact ⟨x, h, by omega, by omega⟩
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    rcases mem_incident.mp hz with hy | hy
    · exact ⟨z.1, hy, by omega, by omega⟩
    have he := target_step z i
    exact ⟨target z, hy, by omega, by omega⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    rcases mem_incident.mp hz with hy | hy
    · exact ⟨z.1, hy, target_step z i⟩
    exact ⟨target z, hy, by omega, by omega⟩

theorem lower_step (ha : 0 < a)
    (hx : x ∈ neighborhood (slab u (a+1) (8*w) i)) (hv : x ∈ volume u w) :
    x ∈ slab u a (8*w) i := by
  obtain ⟨y, hy, h, _⟩ := neighbor_step hx i
  have hl := (mem_slab.mp hy).1
  have hu := mem_slab.mp (volume_face hv (i := i) (by omega))
  exact mem_slab.mpr ⟨by omega, hu.2⟩

theorem peel_low : slab u a b i \ slab u a a i ⊆ slab u (a + 1) b i := by
  intro x hx
  obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp hx
  rw [mem_slab] at hu hv ⊢
  have ht : ((u+a:ℕ):ℤ) < coord i x := lt_of_not_ge fun h => hv ⟨hu.1, h, hu.2.2⟩
  exact ⟨by omega, hu.2⟩

theorem peel_high (hb : 0 < b) : slab u a b i \ slab u b b i ⊆ slab u a (b - 1) i := by
  intro x hx
  obtain ⟨hu, hv⟩ := Finset.mem_sdiff.mp hx
  rw [mem_slab] at hu hv ⊢
  have ht : coord i x < ((u+b:ℕ):ℤ) := lt_of_not_ge fun h => hv ⟨h, hu.2⟩
  exact ⟨hu.1, by omega, hu.2.2⟩

theorem after_peel_low (ha : 0 < a) :
    neighborhood (slab u a (8*w) i \ slab u a a i) ∩ volume u w ⊆ slab u a (8*w) i := by
  intro x hx
  obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hy, h, _⟩ := neighbor_step hu i
  have hl := (mem_slab.mp (peel_low hy)).1
  have hu := mem_slab.mp (volume_face hv (i := i) (by omega))
  exact mem_slab.mpr ⟨by omega, hu.2⟩

theorem trim_volume (hd : 0 < d) (he : e ≤ 8 * w) (ha : 0 < a) :
    neighborhood (slab u a (8*w) i \ slab u a a i) ∩ slab u d e i ⊆ slab u a (8*w) i :=
  (Finset.inter_subset_inter (Finset.Subset.refl _) (slab_volume hd he)).trans
    (after_peel_low ha)

theorem after_peel_high (hb : 0 < b) :
    neighborhood (slab u a b i \ slab u b b i) ∩ slab u a e i ⊆ slab u a b i := by
  intro x hx
  obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hx
  obtain ⟨y, hy, _, h⟩ := neighbor_step hu i
  have hl := (mem_slab.mp (peel_high hb hy)).2.1
  rw [mem_slab] at hv ⊢
  exact ⟨hv.1, by omega, hv.2.2⟩

theorem before_section (ha : 0 < a) :
    neighborhood (slab u (a+1) (8*w) i) ∩ volume u w ⊆
      slab u (a+1) (8*w) i ∪ slab u a a i := by
  intro x hx
  obtain ⟨hu, hv⟩ := Finset.mem_inter.mp hx
  have h := mem_slab.mp (lower_step ha hu hv)
  rw [Finset.mem_union, mem_slab, mem_slab]
  by_cases he : coord i x ≤ ((u+a:ℕ):ℤ)
  · exact Or.inr ⟨h.1, he, h.2.2⟩
  · exact Or.inl ⟨by omega, h.2⟩

end Cross

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
