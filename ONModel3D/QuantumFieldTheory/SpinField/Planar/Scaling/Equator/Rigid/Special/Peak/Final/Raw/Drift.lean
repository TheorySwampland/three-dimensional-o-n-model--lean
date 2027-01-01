module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Exact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bound on the motion of the center inside one patch. -/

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

namespace Patch

variable {P : Tile} (e : Patch P B)
include e

theorem slow (hx : ‖x‖ ≤ 1) :
    P.speed ≤ 2 * (exp P.t * J P.s (P.source x) P.u) := by
  obtain ⟨h₁,h₂⟩ := e.inner hx
  have hb : 0 < second P x := lt_of_lt_of_le (by norm_num) h₂.1
  rw [e.magnification,← mul_assoc,mul_comm 2,mul_assoc]
  exact le_mul_of_one_le_right e.fast.le (by
    rw [← mul_div_assoc,le_div_iff₀ hb]
    linarith only [h₁.1,h₂.2])

theorem speed_le (hx : ‖x‖ ≤ 1) :
    exp P.t * J P.s (P.source x) P.u ≤ 2 * P.speed := by
  obtain ⟨h₁,h₂⟩ := e.inner hx
  have hb : 0 < second P x := lt_of_lt_of_le (by norm_num) h₂.1
  rw [e.magnification,mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hb).mpr (by
    linarith only [h₁.2,h₂.1])) e.fast.le

theorem relative_speed (hx : ‖x‖ ≤ 1) :
    |first P x / second P x - 1| * ‖P.center‖ ≤ 64*P.side := by
  obtain ⟨ha,hb,_⟩ := e.normalized x 0
  have hq := e.relative hx (x := x) (y := 0) (by norm_num)
  have hz : P.source 0 = P.center := by simp [Tile.source]
  rw [show first P 0 = 1 by rw [first,hz,div_self (D_pos e.curve.le _).ne']] at ha
  rw [show second P 0 = 1 by rw [second,hz,div_self (e.slot_positive _).ne']] at hb
  rw [sub_zero] at hq
  have hh : |first P x-second P x| ≤ 2 *
      (|Q P.s (P.source x)-Q P.s (P.source 0)| / Q P.s P.center) := by
    have ht := abs_sub_le (first P x) 1 (second P x)
    rw [abs_sub_comm 1] at ht
    linarith only [ht,ha,hb]
  have hc := (e.inner hx).2.1
  have hp : 0 < second P x := lt_of_lt_of_le (by norm_num) hc
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_mul_eq_mul_div,div_le_iff₀ hp]
  refine (mul_le_mul_of_nonneg_right hh e.centre.le).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ e.radial_pos]
  linarith only [hq,mul_le_mul_of_nonneg_left hx
    (mul_nonneg e.radial_pos.le e.positive.le),
    mul_le_mul_of_nonneg_left hc (mul_nonneg e.radial_pos.le e.positive.le),
    mul_nonneg e.radial_pos.le e.positive.le]

theorem drift (hx : ‖x‖ ≤ 1) :
    dist (P.sample x) (P.sample 0) ≤ 66*P.side*P.speed := by
  let d := exp P.t * J P.s (P.source x) P.u
  have hd : 0 < d := mul_pos (exp_pos _) (J_pos e.curve.le _ e.time.1)
  have ha := e.shift x 0
  rw [show P.source 0 = P.center by simp [Tile.source],sub_zero] at ha
  rw [dist_eq_norm,Tile.sample,Tile.sample,show P.source 0 = P.center by simp [Tile.source],
    moving,moving,← e.rate]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((-d) • P.center) _).trans ?_
  change ‖(-d) • P.source x - (-d) • P.center‖ + _ ≤ _
  rw [← smul_sub,← sub_smul,norm_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hd,ha,
    Real.norm_eq_abs,neg_sub_neg,abs_sub_comm]
  have he : d-P.speed = P.speed * (first P x / second P x - 1) := by
    unfold d
    rw [e.magnification]
    ring
  rw [he,abs_mul,abs_of_pos e.fast,mul_assoc P.speed]
  have hs : d ≤ 2 * P.speed := e.speed_le hx
  linarith only [mul_le_mul_of_nonneg_left (e.relative_speed hx) e.fast.le,
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_right e.positive.le hx) hd.le,
    mul_le_mul_of_nonneg_right hs e.positive.le]

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
