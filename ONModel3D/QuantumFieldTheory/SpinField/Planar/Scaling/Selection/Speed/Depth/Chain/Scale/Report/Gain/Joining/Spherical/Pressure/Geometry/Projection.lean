module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Child contact implies proximity, and proximity implies
parent contact. Both tests use the same spherical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


def close (n b : ℕ) (A : ℝ) (ha : 0 ≤ A) :=
  grid (n*b) (A/(3*n)) (by positivity)

theorem proximity {ha : 0 ≤ A} (hn : 0 < n) (hb : 3 ≤ b)
    {x y : Cell (n*b)} (h : (contact (n*b) A ha).clash x y) :
    (close n b A ha).clash x y := by
  change dist x.center y.center ≤ A/((n*b:ℕ):ℝ) at h
  change dist x.center y.center ≤ A/(3*n)
  refine h.trans (div_le_div_of_nonneg_left ha (by positivity) ?_)
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (Nat.cast_nonneg _)

theorem parent_close {ha : 0 ≤ A} (hA : 6 ≤ A) (hn : 0 < n) (hb : 0 < b)
    {x y : Cell (n*b)} (h : (close n b A ha).clash x y) :
    (contact n A ha).clash (Cell.parent hb x) (Cell.parent hb y) := by
  change dist x.center y.center ≤ A/(3*n) at h
  change dist (Cell.parent hb x).center (Cell.parent hb y).center ≤ A/n
  refine (dist_triangle _ x.center _).trans ?_
  rw [dist_comm _ x.center]
  refine (add_le_add (Cell.parent_dist hb x) ((dist_triangle _ y.center _).trans
    (add_le_add h (Cell.parent_dist hb y)))).trans ?_
  field_simp
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
