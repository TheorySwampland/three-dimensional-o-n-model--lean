module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Device

/-! Locate each terminal annulus in units of the initial letters.
Both interior and exterior statements use the same actual ancestor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Recovery.Layer.Band (domain)
open StatisticalMechanics (move shift)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open scoped Classical

variable {A : Type} [Fintype A] {m g H L : ℕ} {K : Channel (width m) A}
    {w : List Signal.Mark}
local notation "Y" => shell m g H

def blocks (m g H : ℕ) (a : Signal.Mark) := extent m (stop m g H a.2.1)

def hub (m g H : ℕ) (a : Signal.Mark) :=
  width (blocks m g H a) • ancestor m (stop m g H a.2.1+1) a.1

def district (m g H : ℕ) (a : Signal.Mark) (h : ℕ) :=
  StatisticalMechanics.move (hub m g H a) (box (combine h (blocks m g H a)))

theorem district_mem {a : Signal.Mark} {x : Site} {h : ℕ} :
    x ∈ district m g H a h ↔ x-hub m g H a ∈ box (combine h (blocks m g H a)) := by
  rw [district,Block.mem_move_box,mem_box_norm]

theorem district_mono (m g H : ℕ) (a : Signal.Mark) {p q : ℕ} (h : p ≤ q) :
    district m g H a p ⊆ district m g H a q :=
  fun _ hx => district_mem.mpr (Critical.Cut.box_subset
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) (district_mem.mp hx))

theorem hub_close (a : Signal.Mark) :
    a.1 - hub m g H a ∈ box (blocks m g H a) := by
  rw [hub,blocks,width_extent,← radius_extent]
  exact residue_mem ..

theorem district_distance (hb : 1 < width m) (hg : 0 < g) (hh : 0 < H)
    {a : Signal.Mark} (hd : width m * (g*H) ≤ a.2.1) {x : Site}
    (hx : x ∈ district m g H a H) :
    (g:ℝ) * ‖x-a.1‖ ≤ 2*a.2.1 := by
  have h : ‖x-a.1‖ ≤ combine H (blocks m g H a) + (blocks m g H a:ℝ) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (hub m g H a) _).trans
      (add_le_add (mem_box_norm.mp (district_mem.mp hx)) (by
        rw [norm_sub_rev]
        exact mem_box_norm.mp (hub_close a)))
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg g)).trans ?_
  exact_mod_cast aperture hb hg hh hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
