module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Parcel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Rate
import Mathlib.Tactic.Linarith

/-! Bound each center and reference displacement by the common survey box. In particular a nonempty survey provides the required terminal clearance. -/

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

open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Contact (Parcel)
variable {w : List Signal.Mark} {j k : ℕ}
local notation "L" => thickness 4 j

theorem parcel_bounds (h : Parcel m g k j K w) (i : Index w) :
    ‖center (w.get i)‖ ≤ (extentBox m j:ℝ) ∧ (w.get i).2.1 ≤ extentBox m j := by
  have hs := (Survey.included K (shell m g L) w i).trans h.inside
  constructor
  · rw [center,embed_norm]
    exact mem_box_norm.mp (hs (by simp [Survey.support]))
  have he := (norm_le_pi_norm (Survey.axis (w.get i).2.1) 0).trans
    (mem_box_norm.mp (hs (by simp [Survey.support])))
  simpa [Survey.axis,Int.norm_eq_abs] using he

theorem thickness_fits (hg : 0 < g) (h : Parcel m g k j K w) (i : Index w) :
    L ≤ span m j := by
  have ht := (h.gaps.2.2.2 i).1
  have hs := (parcel_bounds h i).2
  exact (Nat.le_mul_of_pos_left _ hg).trans ((Nat.le_mul_of_pos_left _ (width_pos m)).trans
    (ht.trans (hs.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)))))

theorem mother_bound (hb : 1 < width m) (hg : 0 < g) (hh : 0 < H)
    (hd : width m * (g*H) ≤ a.2.1) :
    (g:ℝ) * (‖center a - embed (Survey.hub m g H a)‖ +
      (H:ℝ) * width (blocks m g H a)) ≤ 2 * a.2.1 := by
  have he : g*(H * width (blocks m g H a) + blocks m g H a + blocks m g H a) ≤ 2*a.2.1 :=
    Survey.aperture hb hg hh hd
  have he' : (g:ℝ)*((H:ℝ)*width (blocks m g H a)+blocks m g H a+blocks m g H a) ≤
      2*a.2.1 := by exact_mod_cast he
  have hh' : ‖center a - embed (Survey.hub m g H a)‖ + (H:ℝ)*width (blocks m g H a) ≤
      (H:ℝ)*width (blocks m g H a)+blocks m g H a+blocks m g H a := by
    linarith only [hub_offset m g H a,Nat.cast_nonneg (α := ℝ) (blocks m g H a)]
  exact (mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg g)).trans he'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
