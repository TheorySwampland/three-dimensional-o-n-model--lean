module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The translated terminal input cells and the conditioning band both lie at controlled distance from the marked letter. -/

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

include hb hg hh hd in
theorem band_close (hy : y ∈ band (center a) (scale m g a)) :
    (g:ℝ) * ‖y-center a‖ ≤ 3 * a.2.1 := by
  have h := (Collision.norm_le_radius _).trans hy.2.le
  have hu := scale_upper hb hg (by omega : 4 ≤ H) hd
  have he : (g:ℝ) * Survey.core m g H a ≤ a.2.1 := by
    exact_mod_cast (Survey.core_size hb hg (by omega : 4 ≤ H) hd).1
  have hl := scale_lower hg hh hd
  refine (mul_le_mul_of_nonneg_left (h.trans
    (show scale m g a ≤ (Survey.core m g H a:ℝ) by linarith only [hu,hl]))
    (Nat.cast_nonneg _)).trans ?_
  linarith only [he,Nat.cast_nonneg (α := ℝ) a.2.1]

include hb hg hh hd in
theorem cell_close (hc : Meet.Mixing.Interior K)
    (hx : x ∈ Survey.legRegion K (shell m g H) a) (hy : y ∈ Metric.closedBall (embed x) (1/2)) :
    (g:ℝ) * ‖y-center a‖ ≤ 3 * a.2.1 := by
  have he := Survey.input_distance hc hg (by omega : 0 < H) hd hx hb
  rw [← embed_distance] at he
  have hl : g ≤ a.2.1 := (Nat.le_mul_of_pos_right g (by omega : 0 < H)).trans
    ((Nat.le_mul_of_pos_left _ (width_pos m)).trans hd)
  have ht : (g:ℝ) ≤ a.2.1 := by exact_mod_cast hl
  rw [Metric.mem_closedBall,dist_eq_norm] at hy
  refine (mul_le_mul_of_nonneg_left
    (norm_sub_le_norm_sub_add_norm_sub _ (embed x) _) (Nat.cast_nonneg _)).trans ?_
  unfold center
  linarith only [he,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg g),ht,
    Nat.cast_nonneg (α := ℝ) a.2.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
