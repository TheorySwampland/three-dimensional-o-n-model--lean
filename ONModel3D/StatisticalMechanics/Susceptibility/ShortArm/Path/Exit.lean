module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Cut
public import ONModel3D.StatisticalMechanics.Translation
import Mathlib.Tactic

/-! A path to the far wall already meets every intermediate wall
through the edges of the corresponding inner box. These statements
hold for the translated box as well, with no change of the bond set. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag

open ExternalField.Decay (target)
open PhaseDiagram.Decay.Radial (rad mem_box_iff rad_le_add_step rad_add_step_le)

variable {A : Finset Bond} {x y z : Site} {r R : ℕ} {U S : Finset Site}

theorem mem_wall : x ∈ Wire.wall r ↔ rad x = r :=
  ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨mem_box_iff.mpr h.le,h⟩⟩

theorem rad_edge (e : Bond) :
    rad e.1 ≤ rad (target e) + 1 ∧ rad (target e) ≤ rad e.1 + 1 :=
  ⟨rad_le_add_step _ _,rad_add_step_le _ _⟩

theorem hit_level {d : Site → ℕ} (hU : ∀ u, u ∈ U ↔ d u ≤ r)
    (hS : ∀ u, u ∈ S ↔ d u = r)
    (he : ∀ e : Bond, d e.1 ≤ d (target e) + 1 ∧ d (target e) ≤ d e.1 + 1)
    (hx : x ∈ U) (hy : r ≤ d y) (h : conn A x y) :
    hit (A ∩ bonds U) x S := by
  refine hit_region hx (fun hm => (hS _).mpr (le_antisymm ((hU _).mp hm) hy)) h ?_ ?_
  · intro e hu hv
    rw [hU] at hu hv
    exact (hS _).mpr (by have := (he e).2; omega)
  intro e hv hu
  rw [hU] at hu hv
  exact (hS _).mpr (by have := (he e).1; omega)

theorem hit_box (hx : x ∈ box r) (hy : r ≤ rad y) (h : conn A x y) :
    hit (A ∩ bonds (box r)) x (Wire.wall r) :=
  hit_level (fun _ => mem_box_iff) (fun _ => mem_wall) rad_edge hx hy h

theorem hit_inner (hx : x ∈ box r) (hr : r ≤ R) (h : hit A x (Wire.wall R)) :
    hit (A ∩ bonds (box r)) x (Wire.wall r) := by
  obtain ⟨y,hy,hxy⟩ := h
  exact hit_box hx (hr.trans (mem_wall.mp hy).ge) hxy

theorem hit_outer (hx : x ∉ box r) (hy : rad y ≤ r+1) (h : conn A x y) :
    hit (A \ incidentBonds (box r)) x (Wire.wall (r+1)) := by
  refine hit_cut (P := fun u => u ∉ box r) hx ?_ h ?_ ?_ ?_
  · intro hn
    rw [mem_box_iff] at hn
    exact mem_wall.mpr (by omega)
  · exact fun _ he hu hv => Finset.mem_sdiff.mpr
      ⟨he,fun hi => (mem_incident.mp hi).elim hu hv⟩
  · intro e _ hu hv
    rw [mem_box_iff] at hu hv
    exact mem_wall.mpr (by have := (rad_edge e).1; omega)
  intro e _ hv hu
  rw [mem_box_iff] at hu hv
  exact mem_wall.mpr (by have := (rad_edge e).2; omega)

theorem mem_shifted : x ∈ move z U ↔ x-z ∈ U := by
  rw [← mem_move z (x-z),add_sub_cancel]

theorem hit_moved (hx : x ∈ move z (box r)) (hy : r ≤ rad (y-z)) (h : conn A x y) :
    hit (A ∩ bonds (move z (box r))) x (move z (Wire.wall r)) := by
  refine hit_level (d := fun v => rad (v-z))
    (fun _ => mem_shifted.trans mem_box_iff) (fun _ => mem_shifted.trans mem_wall)
    ?_ hx hy h
  intro e
  rw [target,add_sub_right_comm]
  exact ⟨rad_le_add_step _ _,rad_add_step_le _ _⟩

theorem hit_local (hy : r ≤ rad (y-x)) (h : conn A x y) :
    hit (A ∩ bonds (move x (box r))) x (move x (Wire.wall r)) :=
  hit_moved (by simp [mem_shifted,mem_box_iff]) hy h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag
