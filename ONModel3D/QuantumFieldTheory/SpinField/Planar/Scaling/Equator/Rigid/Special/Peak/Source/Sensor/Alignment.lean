module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Skew
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two sensors of different width on the same angular tile
have identical density and relative scale. Only a small tilt
remains when evaluated at the same index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion

structure Aligned (P Q : Tile) : Prop where
  t : P.t = Q.t
  s : P.s = Q.s
  u : P.u = Q.u
  center : P.center = Q.center
  side : P.side = Q.side
  speed : P.speed = Q.speed
  first : P.width = P.h*breadth P.t P.s P.center P.u
  second : Q.width = Q.h*breadth Q.t Q.s Q.center Q.u
  smaller : Q.width ≤ P.width

def size (P Q : Tile) :=
  max (P.width/(P.side*P.speed)) (max P.h Q.h)

namespace Aligned

variable {P Q : Tile} {B L : ℝ} {q : Point 2}

theorem index (h : Aligned P Q) (y : Point 2) : P.index y = Q.index y := by
  unfold Tile.index
  rw [h.side,h.t,h.s,h.u,h.center]

theorem source (h : Aligned P Q) (x : Point 2) : P.source x = Q.source x := by
  unfold Tile.source
  rw [h.center,h.side]

theorem scale (h : Aligned P Q) (e : P.Regular B L q) (f : Q.Regular B L q)
    (x : Point 2) : P.scale x = Q.scale x := by
  unfold Tile.scale
  rw [h.first,h.second,h.t,h.s,h.u,h.center,h.source,
    mul_div_mul_left _ _ e.sensor.1.ne',mul_div_mul_left _ _ f.sensor.1.ne']

theorem density (h : Aligned P Q) (x : Point 2) : P.density x = Q.density x := by
  unfold Tile.density
  rw [h.t,h.s,h.u,h.source]

theorem input_dist (h : Aligned P Q) (e : P.Regular B L q) (f : Q.Regular B L q)
    (x : Point 2) : dist (P.input x) (Q.input x) ≤ 2*size P Q := by
  have h₁ := skew_bound (atPoint P.s (P.source x)) e.time e.sensor.1.le
  have h₂ := skew_bound (atPoint Q.s (Q.source x)) f.time f.sensor.1.le
  have hp : P.h ≤ size P Q := (le_max_left ..).trans (le_max_right ..)
  have hq : Q.h ≤ size P Q := (le_max_right ..).trans (le_max_right ..)
  unfold input
  rw [h.speed,h.density,h.scale e f,Prod.dist_eq,Prod.dist_eq,dist_self,dist_self,
    max_eq_right dist_nonneg,max_eq_right dist_nonneg,dist_eq_norm,two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h₁.trans hp) (h₂.trans hq))

theorem moved (h : Aligned P Q) (f : Q.Regular B L q) (w p : Point 2) (hp : ‖p‖ ≤ 768) :
    ‖w-P.width • p - (w-Q.width • p)‖ ≤ P.width*768 := by
  rw [sub_sub_sub_cancel_left,← sub_smul,norm_smul,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h.smaller)]
  exact mul_le_mul (by linarith only [f.narrow]) hp (norm_nonneg _)
    ((f.narrow.trans_le h.smaller).le)

end Aligned
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Tile
end
