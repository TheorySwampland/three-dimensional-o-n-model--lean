module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Tile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common bound in the transverse coordinate, obtained by varying
the center while holding the relative displacement fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile

def transverse (P : Tile) (z y p : Point 2) :=
  weight z (P.index y) * Source.Motion.form (P.input (P.index y)) p

def cost (C D L : ℝ) := (8 * C * L + D*C)*6

namespace Regular

variable {P : Tile} {L D : ℝ} {q : Point 2} (e : Regular P B L q)
include e

theorem transverse_bound (hc : 0 ≤ C) (hf : UniformForm C) (hz : ‖z‖ ≤ 1)
    (y p : Point 2) : |P.transverse z y p| ≤ 8*C := by
  unfold transverse
  rcases le_total ‖P.index y‖ 1 with h|h
  · rw [abs_mul]
    exact mul_le_mul (weight_bound hz _) (hf _ (e.bounded _ h) p).1 (abs_nonneg _) (by norm_num)
  rw [weight_zero _ h,zero_mul,abs_zero]
  positivity

theorem transverse_zero (hp : 768 ≤ ‖p‖) (z y : Point 2) : P.transverse z y p = 0 := by
  unfold transverse
  rcases le_total ‖P.index y‖ 1 with h|h
  · rw [form_zero (e.bounded _ h) hp,mul_zero]
  rw [weight_zero _ h,zero_mul]

private theorem within_box (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : UniformForm C)
    (hw : UniformWeight D) (hz : ‖z‖ ≤ 1) (hx : ‖P.index x‖ ≤ 1) (y p : Point 2) :
    |P.transverse z x p - P.transverse z y p| ≤
      Tile.cost C D L / (P.side*P.speed) * ‖x-y‖ := by
  have hl := zero_le_one.trans e.cost
  have hm := e.index_dist hx y
  have hu := hw z hz (P.index x) (P.index y)
  have hh := hf _ (e.bounded _ hx) p
  have hn : 0 ≤ 8*C*L+D*C := by positivity
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm hn).trans_eq (by unfold Tile.cost; ring))
  unfold transverse
  rcases le_total ‖P.index y‖ 1 with hy|hy
  · have hi := (hh.2 _ (e.bounded _ hy)).trans
      (mul_le_mul_of_nonneg_left (e.variation _ hx _ hy) hc)
    exact (product_change (weight_bound hz _) (hf _ (e.bounded _ hy) p).1 hu hi).trans_eq
      (by ring)
  rw [weight_zero z hy,sub_zero] at hu
  rw [weight_zero z hy,zero_mul,sub_zero,abs_mul]
  exact (mul_le_mul hu hh.1 (abs_nonneg _) (by positivity)).trans
    (by linarith only [mul_nonneg (show 0 ≤ 8*C*L by positivity) (norm_nonneg (P.index x-P.index y))])

theorem transverse_diff (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : UniformForm C)
    (hw : UniformWeight D) (hz : ‖z‖ ≤ 1) (x y p : Point 2) :
    |P.transverse z x p - P.transverse z y p| ≤
      Tile.cost C D L / (P.side*P.speed) * ‖x-y‖ := by
  rcases le_total ‖P.index x‖ 1 with hx|hx
  · exact e.within_box hc hd hf hw hz hx y p
  rcases le_total ‖P.index y‖ 1 with hy|hy
  · rw [abs_sub_comm,norm_sub_rev]
    exact e.within_box hc hd hf hw hz hy x p
  simp only [transverse,weight_zero z hx,weight_zero z hy,zero_mul,sub_self,abs_zero]
  have hl := zero_le_one.trans e.cost
  have hs := e.positive
  have ht := e.fast
  unfold Tile.cost
  positivity

end Regular
end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
