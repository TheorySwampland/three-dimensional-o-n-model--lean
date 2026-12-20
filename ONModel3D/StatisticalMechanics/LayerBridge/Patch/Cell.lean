module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import Mathlib.Data.Int.ModEq

/-! Separated cells of side 2l+1 on a grid of period 2l+2,
os/vector/patch.md, lines 37–49. The residue margin permits a full
radius-h neighborhood around each retained site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (Packing mem_internal)

def center (l : ℕ) (a x : Site) : Site :=
  fun j => x j - (x j - a j) % (2 * (l : ℤ) + 2) + l

def cell (l : ℕ) (u : Site) : Finset Site := move u (box l)

theorem mem_cell {l : ℕ} {u z : Site} :
    z ∈ cell l u ↔ ∀ j, -(l : ℤ) ≤ z j - u j ∧ z j - u j ≤ l := by
  have he := mem_move (Λ := box l) u (z-u)
  rw [add_comm, sub_add_cancel, box_mem_iff] at he
  exact he

theorem center_close (l : ℕ) (a x : Site) (h : ℕ)
    (hx : ∀ j, (h : ℤ) ≤ (x j - a j) % (2 * (l : ℤ) + 2) ∧
      (x j - a j) % (2 * (l : ℤ) + 2) ≤ 2 * (l : ℤ) - h) :
    move x (box h) ⊆ cell l (center l a x) := by
  intro z hz
  have hm := mem_cell.mp (show z ∈ cell h x from hz)
  refine mem_cell.mpr fun j => ?_
  unfold center
  have := hx j
  have := hm j
  omega

theorem cell_inside (l : ℕ) (a x : Site) (h : ℕ)
    (hx : ∀ j, (h : ℤ) ≤ (x j - a j) % (2 * (l : ℤ) + 2) ∧
      (x j - a j) % (2 * (l : ℤ) + 2) ≤ 2 * (l : ℤ) - h) :
    cell l (center l a x) ⊆ move x (box (2*l)) := by
  intro z hz
  change z ∈ cell (2*l) x
  refine mem_cell.mpr fun j => ?_
  have hm := mem_cell.mp hz j
  unfold center at hm
  have := hx j
  omega

theorem neighborhood_cell_subset (l : ℕ) (u : Site) :
    neighborhood (cell l u) ⊆ cell (l+1) u := by
  refine (Packing.neighborhood_move_subset u (box l)).trans (Finset.map_subset_map.mpr ?_)
  refine Finset.union_subset (box_succ l) (Finset.union_subset ?_ ?_)
  · intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_internal.mp (Packing.incident_box l he)).1
  · intro z hz
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz
    exact (mem_internal.mp (Packing.incident_box l he)).2

private theorem center_modEq (l : ℕ) (a x : Site) (j : Fin 3) :
    center l a x j ≡ a j + l [ZMOD 2 * (l : ℤ) + 2] := by
  unfold center
  simpa only [sub_sub_cancel] using
    ((Int.mod_modEq (x j - a j) (2 * (l : ℤ) + 2)).sub_left (x j)).add_right (l : ℤ)

theorem cell_separated (l : ℕ) (a x y : Site) (hc : center l a x ≠ center l a y) :
    Disjoint (neighborhood (cell l (center l a x))) (cell l (center l a y)) := by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  apply hc
  funext j
  have hx := mem_cell.mp (neighborhood_cell_subset _ _ hz) j
  have hy := mem_cell.mp hw j
  have hd := ((center_modEq l a y j).trans (center_modEq l a x j).symm).dvd
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
