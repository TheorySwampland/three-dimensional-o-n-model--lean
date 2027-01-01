module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Weight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Coordinates of one angular tile. The parameter cube is fixed;
the observation, carried width and volume factor vary inside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

structure Tile where
  t : ℝ
  s : ℝ
  u : ℝ
  h : ℝ
  center : Point 2
  side : ℝ
  speed : ℝ
  width : ℝ

namespace Tile

variable (P : Tile)

def source (x : Point 2) := P.center + P.side • x

def sample (x : Point 2) := moving P.t P.s (P.source x) P.u

def index (w : Point 2) :=
  P.side⁻¹ • (original P.t P.s P.u w - P.center)

def density (x : Point 2) := jacobian P.t P.s (P.source x) P.u

def scale (x : Point 2) := P.width / (P.h * breadth P.t P.s (P.source x) P.u)

def tilt (x : Point 2) := skew (atPoint P.s (P.source x)) P.u P.h

def input (x : Point 2) : Source.Motion.Input :=
  (P.speed^3/P.density x, P.scale x, P.tilt x)

def kernel (x w : Point 2) :=
  cut (1/4) x * (P.width⁻¹^3 * (P.scale x)^3 *
    localKernel (P.tilt x) (P.width⁻¹ • P.scale x • (w-P.sample x)))

def factor := (P.side * P.speed)^3

def body (z w p : Point 2) :=
  let x := P.index (w-P.width • p)
  weight z x * form (P.input x) p

def test (z w : Point 2) := ∫ p, P.body z w p

structure Regular (P : Tile) (B L : ℝ) (q : Point 2) : Prop where
  curve : 0 < P.s
  time : P.u ∈ Icc (0:ℝ) 1
  sensor : P.h ∈ Ioc (0:ℝ) (1/100)
  positive : 0 < P.side
  fast : 0 < P.speed
  narrow : 0 < P.width
  unit : 0 < B
  cost : 1 ≤ L
  slow : ∀ x : Point 2, ‖x‖ ≤ 1 → P.speed ≤ 2 * (exp P.t * J P.s (P.source x) P.u)
  bounded : ∀ x : Point 2, ‖x‖ ≤ 1 → P.input x ∈ suitable
  localize : ∀ x : Point 2, ‖x‖ ≤ 1 → dist (P.sample x) (B • q) + 768*P.width ≤ B
  variation : ∀ x : Point 2, ‖x‖ ≤ 1 → ∀ y : Point 2, ‖y‖ ≤ 1 →
    dist (P.input x) (P.input y) ≤ L * ‖x-y‖

variable {P} {L : ℝ} {q : Point 2}

namespace Regular

variable (e : Regular P B L q)
include e

theorem index_sample (x : Point 2) : P.index (P.sample x) = x := by
  rw [index,sample,original_moving _ e.curve.le e.time,source,add_sub_cancel_left,
    inv_smul_smul₀ e.positive.ne']

theorem sample_index (x : Point 2) : P.sample (P.index x) = x := by
  rw [sample,source,index,smul_inv_smul₀ e.positive.ne',add_comm P.center,
    sub_add_cancel,moving_original _ e.curve.le e.time]

theorem index_dist (hx : ‖P.index x‖ ≤ 1) (y : Point 2) :
    ‖P.index x-P.index y‖ ≤ 6 / (P.side*P.speed) * ‖x-y‖ := by
  have hd := moving_distance P.t e.curve.le e.time (P.source (P.index x)) (P.source (P.index y))
  change _ ≤ 3*‖P.sample (P.index x) - P.sample (P.index y)‖ at hd
  rw [e.sample_index,e.sample_index,source,source,add_sub_add_left_eq_sub,
    ← smul_sub,norm_smul,Real.norm_of_nonneg e.positive.le] at hd
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos e.positive e.fast)]
  have hs := e.slow _ hx
  unfold source at hs
  linarith only [hd,mul_le_mul_of_nonneg_right hs
    (mul_nonneg e.positive.le (norm_nonneg (P.index x-P.index y)))]

end Regular
end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
