module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Relative scales for a patch whose extent is small compared with
its distance from the origin and with the local physical unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Equator.Quiet.Sphere

structure Patch (P : Tile) (B : ℝ) : Prop where
  curve : 0 < P.s
  time : P.u ∈ Icc (0:ℝ) 1
  sensor : P.h ∈ Ioc (0:ℝ) (1/100)
  positive : 0 < P.side
  small : 1000*P.side ≤ ‖P.center‖
  rate : P.speed = exp P.t * J P.s P.center P.u
  size : 1000*P.side*P.speed ≤ B
  scale : P.width = P.h * breadth P.t P.s P.center P.u
  narrow : 1000*P.width ≤ B

namespace Patch

variable {P : Tile} (e : Patch P B)
include e

theorem centre : 0 < ‖P.center‖ :=
  (mul_pos (by norm_num : (0:ℝ) < 1000) e.positive).trans_le e.small

theorem fast : 0 < P.speed := by
  rw [e.rate]
  exact mul_pos (exp_pos _) (J_pos e.curve.le _ e.time.1)

theorem width : 0 < P.width := by
  rw [e.scale]
  exact mul_pos e.sensor.1 (breadth_pos _ e.curve _ e.time.1)

theorem unit : 0 < B :=
  (mul_pos (by norm_num : (0:ℝ) < 1000) e.width).trans_le e.narrow

theorem shift (x y : Point 2) : ‖P.source x-P.source y‖ = P.side * ‖x-y‖ := by
  rw [Tile.source,Tile.source,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
    Real.norm_of_nonneg e.positive.le]

theorem near (hx : ‖x‖ ≤ 1) : ‖P.source x‖ ≤ 2*‖P.center‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg e.positive.le]
  linarith only [mul_le_of_le_one_right e.positive.le hx,e.small,e.positive]

omit e in
theorem quadratic_delta (x y : Point 2) :
    |Source.quadratic x-Source.quadratic y| ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  have he : Source.quadratic x-Source.quadratic y = ((x+y) ⬝ᵥ (x-y))/4 := by
    rw [quadratic_dot,quadratic_dot,add_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_comm y x]
    ring
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),div_le_iff₀ (by norm_num : (0:ℝ)<4),
    ← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  refine (square_pair _ _).trans ?_
  have hx := (quadratic_norm (x+y)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 16))
    (quadratic_norm (x-y)) (Source.quadratic_nonneg _) (by positivity)).trans_eq ?_
  ring

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
