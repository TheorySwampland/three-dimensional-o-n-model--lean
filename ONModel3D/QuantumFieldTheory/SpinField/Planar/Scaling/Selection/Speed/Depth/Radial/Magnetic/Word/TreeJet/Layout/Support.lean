module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Radius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stopped ring separates two boxes around the original marked
site even when the point is a corner of its ancestor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

def inner (m j d : ℕ) (p : Site) :=
  StatisticalMechanics.move (hub m j d p) (box (combine (reach m j d/2) (cell m j d)))

def outer (m j d : ℕ) (p : Site) :=
  StatisticalMechanics.move (hub m j d p) (box (combine (reach m j d) (cell m j d)))

def inputs (K : Channel (width m) A) (j d : ℕ) (p : Site) :=
  Meet.Erase.inputs K (report m j d p).2 (report m j d p).1

theorem offset (m j d : ℕ) (p : Site) :
    ‖p - hub m j d p‖ ≤ (cell m j d : ℝ) := by
  rw [hub,center,zero_add,cell,width_extent,← radius_extent]
  exact mem_box_norm.mp (residue_mem ..)

theorem coarse_mem {n : ℕ} :
    x ∈ StatisticalMechanics.move (hub m j d p) (box (combine n (cell m j d))) ↔
      origin m j d x - origin m j d p ∈ box n := by
  rw [origin,Selection.Return.Local.Digit.Hole.ancestor_index,radius_extent]
  rw [mem_box_norm,← Block.mem_move_box,← Block.mem_ball]
  rfl

theorem inputs_sides (hc : Meet.Mixing.Interior K) (hx : x ∈ inputs K j d p) :
    x ∈ outer m j d p ∧ x ∉ inner m j d p := by
  have hy := (Survey.ring_mem _ _ _).mp (Survey.inputs_ancestor hc hx)
  exact ⟨coarse_mem.mpr hy.1,fun he => hy.2 (coarse_mem.mp he)⟩

namespace Room

variable (h : Room m j d)
include h

theorem center_le (p : Site) :
    (d:ℝ)/8 + ‖p - hub m j d p‖ ≤ combine (reach m j d/2) (cell m j d) := by
  refine (add_le_add le_rfl (offset m j d p)).trans ?_
  rw [combine,Nat.cast_add]
  refine add_le_add ?_ le_rfl
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<8),mul_comm]
  exact_mod_cast h.radii.1

theorem rim_le (p : Site) :
    (combine (reach m j d) (cell m j d) : ℝ) + ‖p - hub m j d p‖ ≤ (d:ℝ)/2 := by
  refine (add_le_add le_rfl (offset m j d p)).trans ?_
  rw [le_div_iff₀ two_pos,mul_comm]
  exact_mod_cast h.radii.2.1

theorem within (hx : ‖x-p‖ ≤ (d:ℝ)/8) : x ∈ inner m j d p :=
  (Block.mem_move_box _ _ _).mpr ((norm_sub_le_norm_sub_add_norm_sub _ p _).trans
    ((add_le_add hx le_rfl).trans (h.center_le p)))

theorem limit (hx : x ∈ outer m j d p) : ‖x-p‖ ≤ (d:ℝ)/2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (hub m j d p) _).trans ?_
  rw [norm_sub_rev (hub m j d p) p]
  exact (add_le_add ((Block.mem_move_box _ _ _).mp hx) le_rfl).trans (h.rim_le p)

theorem annular (hc : Meet.Mixing.Interior K) (hx : x ∈ inputs K j d p) :
    (d:ℝ)/8 < ‖x-p‖ ∧ ‖x-p‖ ≤ (d:ℝ)/2 := by
  obtain ⟨ho,hi⟩ := inputs_sides hc hx
  exact ⟨lt_of_not_ge (fun he => hi (h.within he)),h.limit ho⟩

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
