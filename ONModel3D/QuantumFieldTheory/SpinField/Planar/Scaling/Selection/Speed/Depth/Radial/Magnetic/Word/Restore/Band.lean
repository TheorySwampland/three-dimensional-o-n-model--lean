module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Location
import Mathlib.Tactic.Linarith

/-! The annulus for the marked conditional expectation lies in the inner quarter. Its own terminal input cells lie outside the annulus. -/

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
open Survey (Index shell blocks stop thickness)
open scoped Classical

variable {A : Type} [Fintype A] {m g H N : ℕ} {K : Channel (width m) A}
    {a : Signal.Mark} {x : Site} {y : Point 2}

variable (hb : 1 < width m) (hg : 0 < g) (hh : 128 ≤ H)
    (hd : width m * (g*H) ≤ a.2.1)

include hb hg hh hd

theorem band_inner : band (center a) (scale m g a) ⊆ inner m g H a := by
  intro y hy
  apply (in_box (H/4)).mpr
  have hx := (Collision.norm_le_radius _).trans hy.2.le
  have hu := scale_upper hb hg (by omega : 4 ≤ H) hd
  have hr : 2 * blocks m g H a ≤ Survey.core m g H a := by
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (show 0 < H/4 by omega))
    unfold width
    omega
  have he : (2:ℝ) * blocks m g H a ≤ Survey.core m g H a := by exact_mod_cast hr
  have hs : (0:ℝ) ≤ Survey.core m g H a := by positivity
  rw [← Nat.cast_mul]
  change _ ≤ (Survey.core m g H a:ℝ)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (center a) _).trans ?_
  linarith only [hx,hu,he,hs,hub_offset m g H a]

theorem cell_beyond (hc : Meet.Mixing.Interior K)
    (hx : x ∈ Survey.legRegion K (shell m g H) a) :
    Metric.closedBall (embed x) (1/2) ⊆ beyond (center a) (scale m g a) := by
  intro y hy
  have hout : (Survey.core m g H a : ℝ) < ‖x-a.1‖ := by
    by_contra! h
    exact Survey.inner_clear hc hx (Survey.core_field ((mem_move_box ..).mpr h))
  have hu := scale_upper hb hg (by omega : 4 ≤ H) hd
  have hl := scale_lower hg hh hd
  rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev] at hy
  rw [← embed_distance] at hout
  refine le_trans ?_ (Collision.norm_le_radius _)
  change scale m g a ≤ ‖y - embed a.1‖
  linarith only [hu,hl,hout,hy,norm_sub_le_norm_sub_add_norm_sub (embed x) y (embed a.1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
