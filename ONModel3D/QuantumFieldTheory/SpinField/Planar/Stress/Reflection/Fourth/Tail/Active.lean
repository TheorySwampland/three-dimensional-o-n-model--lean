module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Geometry

/-! # Every active end contains a counted arm from a buffered patch -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open WallGate WallGate.Angle

variable {t u s L n r R : ℕ} {Ω : Finset Site} {x y : Site} {i : Fin 2}

theorem Stage.active_le (m : Stage) {A D : Finset Site} (ω : BondState A)
    (h : ∀ x ∈ cubeWall r, ∀ y ∈ cubeWall R, m.link ω x y →
      ∃ z ∈ m.V, z ∈ D ∧ m.link ω x z ∧ m.reaches ω z) :
    (Band.active (Band.record m.s m.L ω) m.i r R).card ≤ (m.arms m.V D ω).card := by
  refine Finset.card_le_card_of_injOn (m.name ω) ?_ ?_
  · intro x hx
    obtain ⟨hx, y, hy, hxy⟩ := Band.active_reaches hx
    obtain ⟨z, hz, hd, h₁, h₂⟩ := h _ hx _ hy hxy
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_inter.mpr ⟨hz, hd⟩, h₂⟩, (name_eq h₁).symm⟩
  · intro x hx y hy he
    exact Band.active_distinct hx hy (link_of_name_eq he)

theorem wall_in (hu : u < r) (hr : r ≤ L) (hx : x ∈ cubeWall r) :
    x ∈ annulus u L :=
  Finset.mem_sdiff.mpr ⟨box_le_box hr (Finset.mem_sdiff.mp hx).1, fun h =>
    (Finset.mem_sdiff.mp hx).2 (box_le_box (by omega : u ≤ r-1) h)⟩

theorem near_active (hs : 2 * (u+1) ≤ s) (hl : 16 * s ≤ L)
    (ω : BondState (annulus u L)) (i : Fin 2) :
    (Band.ends s L (Band.record s L ω) i false).card ≤
      ((near s u L i).arms (near s u L i).V (cubeWall s) ω).card := by
  refine Stage.active_le (r := s) (R := 2*s) (near s u L i) ω ?_
  intro x hx y hy hxy
  exact ⟨x, Finset.mem_inter.mpr ⟨wall_in (by omega : u < s) (by omega) hx,
    box_le_box (by omega : s ≤ 2 * s) (Finset.mem_sdiff.mp hx).1⟩, hx, Band.refl _ _ _,
    y, Finset.mem_union.mpr (.inr hy), hxy⟩

theorem middle_hit {A : Finset Site} {ω : BondState A} (hs : 1 ≤ s) (hl : 16 * s ≤ L)
    (hx : x ∈ cubeWall L) (hy : y ∈ cubeWall (L / 2))
    (hxy : connected (Band.record s L ω) i x y) :
    ∃ z ∈ cubeWall (3 * L / 4), connected (Band.record s L ω) i x z := by
  have h₁ : x ∉ box (3 * L / 4 - 1) := fun h =>
    (Finset.mem_sdiff.mp hx).2 (box_le_box (by omega : 3 * L / 4 - 1 ≤ L - 1) h)
  have h₂ : y ∈ box (3 * L / 4 - 1) :=
    box_le_box (by omega : L/2 ≤ 3*L/4-1) (Finset.mem_sdiff.mp hy).1
  refine Band.hits_wall (s := s) (L := L) (U := {z | z ∉ box (3 * L / 4 - 1)})
    h₁ (fun h => h h₂) ?_ ?_ (Band.record_sub hxy)
  · intro a ha b hb
    have hh := box_le_box (by omega : L / 2 - 1 ≤ 3 * L / 4 - 1)
    exact .inr ⟨fun h => ha (hh h), fun h => hb (hh h)⟩
  · exact fun _ ha hw _ hb => stay_out (by omega : 1 ≤ 3 * L / 4) ha hw hb

theorem far_active (hs : 2 * (u+1) ≤ s) (hl : 16 * s ≤ L)
    (ω : BondState (annulus u L)) (i : Fin 2) :
    (Band.ends s L (Band.record s L ω) i true).card ≤
      ((far s u L i).arms (far s u L i).V (cubeWall (3 * L / 4)) ω).card := by
  refine Stage.active_le (r := L) (R := L/2) (far s u L i) ω ?_
  intro x hx y hy hxy
  obtain ⟨z, hz, hz'⟩ := middle_hit (by omega : 1 ≤ s) hl hx hy hxy
  refine ⟨z, Finset.mem_sdiff.mpr ⟨wall_in (by omega : u < 3 * L / 4) (by omega) hz,
    ?_⟩, hz, hz', y, Finset.mem_union.mpr (.inl hy), Band.trans (Band.symm hz') hxy⟩
  exact fun he => (Finset.mem_sdiff.mp hz).2
    (box_le_box (by omega : L / 2 - 1 ≤ 3 * L / 4 - 1) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
