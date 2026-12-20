module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Area
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Geometry
import all ONModel3D.StatisticalMechanics.LayerBridge.Surface.Geometry

/-! A box containing the six slabs and the translated local windows
used for the surface average, os/vector/surface.md, lines 3–10 and 42–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Prism PhaseDiagram.Pressure

variable {b L : ℕ} {r : Fin 3 → ℕ}

theorem slab_subset (hb : ∀ k, r k + 2 ≤ b) (i : Side) :
    (panel L b r i).slab ⊆ box (L+b) := by
  intro x hx
  obtain ⟨hn, hl⟩ := slab_bounds hx
  refine (box_mem_iff _ _).mpr fun j => ?_
  by_cases hj : j = i.1
  · subst j
    have := hb i.1
    unfold position at hn
    split at hn <;> omega
  · have := hl j hj
    omega

theorem shift_subset (hb : ∀ k, r k + 2 ≤ b) (i : Side) {x : Site}
    (hx : x ∈ (panel L b r i).base) (w : ℕ) :
    move (Pi.single i.1 (panel L b r i).t + x) (box w) ⊆ box (L+b+w) := by
  let a : Site := Pi.single i.1 (panel L b r i).t + x
  have ha : a ∈ box (L+b) := by
    apply slab_subset hb i
    refine mem_column.mpr ⟨0, Nat.zero_le _, ?_⟩
    rw [Nat.cast_zero, add_zero]
    exact (mem_move _ _).mpr hx
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
  change a + y ∈ box (L+b+w)
  refine (box_mem_iff _ _).mpr fun j => ?_
  have h₁ := (box_mem_iff _ _).mp ha j
  have h₂ := (box_mem_iff _ _).mp hy j
  rw [Pi.add_apply]
  omega

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
