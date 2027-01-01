module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Cell

/-! All inner sphere cells lie outside every other terminal block.
The same statement holds for every input used by another report. -/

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

variable (hb : 1 < width m) (hg : 0 < g) (hh : 0 < H)
    (hd : ∀ i : Index w, width m * (g*H) ≤ (w.get i).2.1)
    (hs : Spaced g w) {i j : Index w}

include hb hg hh hd hs

theorem distance_outside (hi : j ≠ i) {x : Site}
    (hx : (g:ℝ) * ‖x-(w.get j).1‖ ≤ 2*(w.get j).2.1) :
    x ∉ district m g H (w.get i) H := by
  intro h
  have hv := district_distance hb hg hh (hd i) h
  rw [norm_sub_rev x _] at hv
  have h₃ := mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub (w.get i).1 x (w.get j).1) (Nat.cast_nonneg (α := ℝ) g)
  linarith only [hv,hx,h₃,hs i j hi.symm,Nat.cast_nonneg (α := ℝ) (w.get i).2.1,
    Nat.cast_nonneg (α := ℝ) (w.get j).2.1]

theorem district_apart (hi : j ≠ i) :
    Disjoint (district m g H (w.get i) H) (district m g H (w.get j) H) :=
  disjoint_left.mpr fun _ hx hy => distance_outside hb hg hh hd hs hi
    (district_distance hb hg hh (hd j) hy) hx

theorem inputs_apart (hc : Meet.Mixing.Interior K) (hi : j ≠ i) {x : Site}
    (hx : x ∈ Meet.Erase.inputs K (Y (w.get j)).2 (Y (w.get j)).1) :
    x ∉ district m g H (w.get i) H :=
  distance_outside hb hg hh hd hs hi (input_distance hc hg hh (hd j) hx hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
