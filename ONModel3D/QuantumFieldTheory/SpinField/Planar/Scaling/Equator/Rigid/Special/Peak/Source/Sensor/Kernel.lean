module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sensor.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Transverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the displacement in the inverse chart from the
small change in the centered integrand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

variable {P Q : Tile} {B L C D : ℝ} {q z p : Point 2}

theorem size_pos (e : P.Regular B L q) (Q : Tile) :
    0 < size P Q := e.sensor.1.trans_le ((le_max_left ..).trans (le_max_right ..))

def charge (C D L : ℝ) := cost C D L * 768 + 16*C

namespace Aligned

variable (h : Aligned P Q) (e : P.Regular B L q) (f : Q.Regular B L q)
include h e f

theorem transverse (hc : 0 ≤ C) (hf : UniformForm C) (hz : ‖z‖ ≤ 1) (y p : Point 2) :
    |P.transverse z y p - Q.transverse z y p| ≤ 16*C*size P Q := by
  have hs := size_pos e Q
  unfold Tile.transverse
  rw [h.index,← mul_sub,abs_mul]
  rcases le_total ‖Q.index y‖ 1 with hy|hy
  · have hd := (hf _ (e.bounded _ hy) p).2 _ (f.bounded _ hy)
    refine (mul_le_mul (weight_bound hz _) (hd.trans
      (mul_le_mul_of_nonneg_left (h.input_dist e f _) hc)) (abs_nonneg _)
      (by norm_num)).trans_eq ?_
    ring
  rw [weight_zero _ hy,abs_zero,zero_mul]
  positivity

theorem body_diff (hc : 0 ≤ C) (hd : 0 ≤ D) (hf : UniformForm C)
    (hw : UniformWeight D) (hz : ‖z‖ ≤ 1) (w : Point 2) (hp : ‖p‖ ≤ 768) :
    |P.body z w p - Q.body z w p| ≤ charge C D L * size P Q := by
  let y := w - Q.width • p
  refine (abs_sub_le _ (P.transverse z y p) _).trans ?_
  rw [charge,add_mul]
  refine add_le_add ?_ (h.transverse e f hc hf hz y p)
  have hp' := e.positive
  have ht := e.fast
  have hl : 0 ≤ L := zero_le_one.trans e.cost
  have hk : 0 ≤ cost C D L := by unfold cost; positivity
  refine (e.transverse_diff hc hd hf hw hz (w-P.width • p) y p).trans
    ((mul_le_mul_of_nonneg_left (h.moved f w p hp) (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (show P.width/(P.side*P.speed) ≤ size P Q from le_max_left ..)
      (by positivity : 0 ≤ cost C D L * 768))

end Aligned
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile
end
