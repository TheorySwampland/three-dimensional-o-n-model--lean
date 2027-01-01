module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A field point within three aperture units of a different mark misses the present report cube. Its distance still has the common finite upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Recovery.Layer.Band.Tree (extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor)
open Letter.Packet.Field.Annulus (within beyond band)
open QFTInfra.Foundation (Point)
open Survey (Index shell blocks stop thickness extentBox)
open scoped Classical

variable {A : Type} [Fintype A] {m g H N : ℕ} {K : Channel (width m) A}
    {a : Signal.Mark} {x : Site} {y : Point 2}

open Contact (Parcel)
variable {w : List Signal.Mark} {j k : ℕ} {i l : Index w}
local notation "L" => thickness 4 j

theorem misses (hb : 1 < width m) (hg : 0 < g) (h : Parcel m g k j K w) (hl : l ≠ i)
    (hy : (g:ℝ) * ‖y - center (w.get l)‖ ≤ 3 * (w.get l).2.1) :
    y ∉ cube m (stop m g L (w.get i).2.1) L (mother m g L (w.get i)) := by
  intro he
  have hz := (in_box L).mp he
  have h₁ := mother_bound hb hg h.gaps.2.1 (h.gaps.2.2.2 i).1
  have h₂ := h.gaps.2.2.1 i l hl.symm
  rw [← embed_distance] at h₂
  change 4 * _ < (g:ℝ) * ‖center (w.get i) - center (w.get l)‖ at h₂
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (center (w.get i)) y (center (w.get l))
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (center (w.get i))
    (embed (Survey.hub m g L (w.get i))) y
  rw [norm_sub_rev y] at hz
  have hm := mul_le_mul_of_nonneg_left (h₃.trans
    (add_le_add (h₄.trans (add_le_add le_rfl hz)) le_rfl)) (Nat.cast_nonneg g)
  linarith only [hm,h₁,h₂,hy,Nat.cast_nonneg (α := ℝ) (w.get i).2.1,
    Nat.cast_nonneg (α := ℝ) (w.get l).2.1]

theorem stays (hb : 1 < width m) (hg : 0 < g) (h : Parcel m g k j K w)
    (hy : (g:ℝ) * ‖y - center (w.get l)‖ ≤ 3 * (w.get l).2.1) (i : Index w) :
    y ∈ cube m (stop m g L (w.get i).2.1) (span m j) (mother m g L (w.get i)) := by
  apply (in_box _).mpr
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  have h₁ := mother_bound hb hg h.gaps.2.1 (h.gaps.2.2.2 i).1
  have h₂ := (le_mul_of_one_le_left (by positivity) hg').trans h₁
  have h₃ := (le_mul_of_one_le_left (norm_nonneg _) hg').trans hy
  have h₄ := norm_sub_le_norm_sub_add_norm_sub y (center (w.get i))
    (embed (Survey.hub m g L (w.get i)))
  have h₅ := norm_le_norm_sub_add y (center (w.get l))
  have h₆ := norm_sub_le y (center (w.get i))
  have hb' (q : Index w) : ((w.get q).2.1:ℝ) ≤ extentBox m j :=
    Nat.cast_le.mpr (parcel_bounds h q).2
  have hw : (1:ℝ) ≤ width (blocks m g L (w.get i)) := by exact_mod_cast width_pos _
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg _) hw)
  rw [span,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h₂,h₃,h₄,h₅,h₆,hb' l,hb' i,(parcel_bounds h l).1,(parcel_bounds h i).1,
    Nat.cast_nonneg (α := ℝ) (extentBox m j),
    show 0 ≤ (L:ℝ)*width (blocks m g L (w.get i)) by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
