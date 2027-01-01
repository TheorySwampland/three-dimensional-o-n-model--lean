module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Datum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The four elementary coordinates of the patch remain in a fixed
compact box. -/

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

theorem coeff_nonneg : 0 ≤ coeff P :=
  div_nonneg (mul_nonneg (mul_nonneg e.sensor.1.le e.time.1) (sqrt_nonneg _))
    (e.slot_positive _).le

theorem small_coeff : coeff P*‖P.center‖ ≤ P.h := by
  have hq := e.slot_positive P.center
  have hh := e.sensor.1
  have hu := e.time.1
  have he := skew_bound (atPoint P.s P.center) e.time hh.le
  rw [skew,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (mul_nonneg hh.le hu),
    slot,quadratic_atPoint e.curve.le,atPoint,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (sqrt_nonneg _)] at he
  unfold slotAt at hq
  rw [abs_of_pos hq] at he
  unfold coeff slotAt
  exact le_trans (le_of_eq (by ring)) he

theorem inner (hx : ‖x‖ ≤ 1) :
    first P x ∈ Icc (3/4:ℝ) (5/4) ∧ second P x ∈ Icc (3/4:ℝ) (5/4) := by
  obtain ⟨h₁,h₂,_⟩ := e.normalized x 0
  have hc : |Q P.s (P.source x)-Q P.s P.center| / Q P.s P.center ≤ 1/4 :=
    (div_le_iff₀ e.radial_pos).mpr (by linarith only [e.close hx])
  have hz : P.source 0 = P.center := by simp [Tile.source]
  have ha : first P 0 = 1 := by rw [first,hz,div_self (D_pos e.curve.le _).ne']
  have hb : second P 0 = 1 := by rw [second,hz,div_self (e.slot_positive _).ne']
  rw [hz,ha] at h₁
  rw [hz,hb] at h₂
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h₁.trans hc)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (h₂.trans hc)
  exact ⟨⟨by linarith only [h₃],by linarith only [h₄]⟩,
    ⟨by linarith only [h₅],by linarith only [h₆]⟩⟩

theorem member (hx : ‖x‖ ≤ 1) : datum P x ∈ domain := by
  obtain ⟨h₁,h₂⟩ := e.inner hx
  have hd := D_pos e.curve.le P.center
  have hs := e.slot_positive P.center
  have hr := Q_nonneg e.curve.le (P.source x)
  refine ⟨h₁,h₂,⟨div_nonneg (mul_nonneg hr (sub_nonneg.mpr e.time.2))
    (mul_pos hd hs).le,?_⟩,?_⟩
  · change third P x ≤ _
    rw [third,div_le_iff₀ (mul_pos hd hs)]
    refine (mul_le_of_le_one_right hr (sub_le_self _ e.time.1)).trans ?_
    have hp := le_mul_of_one_le_right hd.le (e.slot_le P.center)
    unfold D at hp ⊢
    linarith only [hp,e.radial_pos,(abs_le.mp (e.close hx)).2]
  change coeff P • P.source x ∈ closedBall (0:Point 2) 2
  rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg e.coeff_nonneg]
  linarith only [mul_le_mul_of_nonneg_left (e.near hx) e.coeff_nonneg,e.small_coeff,e.sensor.2]

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
