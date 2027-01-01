module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Relative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A normalized coordinate system for the elementary parameters
of the centered probe. The first three coordinates are affine in
the quadratic function after normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Patch

abbrev Datum := ℝ × ℝ × ℝ × Point 2

def domain : Set Datum := Icc (3/4:ℝ) (5/4) ×ˢ Icc (3/4:ℝ) (5/4) ×ˢ
  Icc (0:ℝ) 2 ×ˢ closedBall 0 2

def slotAt (P : Tile) (z : Point 2) := 1+P.u*Q P.s z

def first (P : Tile) (x : Point 2) := D P.s (P.source x) / D P.s P.center

def second (P : Tile) (x : Point 2) := slotAt P (P.source x) / slotAt P P.center

def third (P : Tile) (x : Point 2) :=
  Q P.s (P.source x)*(1-P.u)/(D P.s P.center*slotAt P P.center)

def coeff (P : Tile) := P.h * P.u * √P.s / slotAt P P.center

def datum (P : Tile) (x : Point 2) :=
  (first P x, second P x, third P x, coeff P • P.source x)

def model (v : Datum) : Source.Motion.Input :=
  ((v.2.1/v.1)^3 / (1+2*v.2.2.1/(v.1*v.2.1)),
    v.2.1^2/v.1,v.2.1⁻¹ • v.2.2.2)

variable {P : Tile} (e : Patch P B)
include e

theorem slot_le (x : Point 2) : 1 ≤ slotAt P x :=
  le_add_of_nonneg_right (mul_nonneg e.time.1 (Q_nonneg e.curve.le _))

theorem slot_positive (x : Point 2) : 0 < slotAt P x := one_pos.trans_le (e.slot_le x)

theorem normalized (x y : Point 2) :
    |first P x - first P y| ≤ |Q P.s (P.source x)-Q P.s (P.source y)| / Q P.s P.center ∧
    |second P x - second P y| ≤ |Q P.s (P.source x)-Q P.s (P.source y)| / Q P.s P.center ∧
    |third P x - third P y| ≤ |Q P.s (P.source x)-Q P.s (P.source y)| / Q P.s P.center := by
  have hr := e.radial_pos
  have hd := D_pos e.curve.le P.center
  have hs := e.slot_positive P.center
  have hu := e.time.1
  have h₁ : Q P.s P.center ≤ D P.s P.center := le_add_of_nonneg_left zero_le_one
  have h₂ : P.u*Q P.s P.center ≤ slotAt P P.center := le_add_of_nonneg_left zero_le_one
  refine ⟨?_,?_,?_⟩
  · rw [first,first,← sub_div,show D P.s (P.source x) - D P.s (P.source y) =
      Q P.s (P.source x)-Q P.s (P.source y) from add_sub_add_left_eq_sub ..,abs_div,abs_of_pos hd]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hr h₁
  · rw [second,second,← sub_div,show slotAt P (P.source x) - slotAt P (P.source y) =
      P.u*Q P.s (P.source x)-P.u*Q P.s (P.source y) from add_sub_add_left_eq_sub ..,
      ← mul_sub,abs_div,abs_of_pos hs,abs_mul,abs_of_nonneg hu,div_le_div_iff₀ hs hr,
      mul_comm P.u,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
  rw [third,third,← sub_div,← sub_mul,abs_div,abs_of_pos (mul_pos hd hs),abs_mul,
    abs_of_nonneg (sub_nonneg.mpr e.time.2),div_le_div_iff₀ (mul_pos hd hs) hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_trans (mul_le_of_le_one_left hr.le
    (sub_le_self _ hu)) (h₁.trans (le_mul_of_one_le_right hd.le (e.slot_le _)))) (abs_nonneg _)

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
