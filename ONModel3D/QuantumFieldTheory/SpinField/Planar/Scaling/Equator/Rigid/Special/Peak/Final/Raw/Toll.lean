module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize the averaged test at the physical unit of the response.
Only a small power of the ratio of the two chart widths remains. -/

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

def toll (P : Tile) (B C : ℝ) := 2*C*(1+B/(P.side*P.speed))^(1/8:ℝ)

variable {P : Tile} {L : ℝ} {q : Point 2}

namespace Regular

variable (e : Regular P B L q)
include e

theorem toll_le (hC : 1 ≤ C) : 2*C ≤ P.toll B C := by
  have hp := e.positive
  have hs := e.fast
  have hu := e.unit
  exact le_mul_of_one_le_right (mul_nonneg zero_le_two (zero_le_one.trans hC))
    (one_le_rpow (le_add_of_nonneg_right (by positivity)) (by norm_num))

theorem toll_pos (hC : 1 ≤ C) : 0 < P.toll B C :=
  (mul_pos two_pos (zero_lt_one.trans_le hC)).trans_le (e.toll_le hC)

theorem estimate (hC : 1 ≤ C) (h : TestBound L C) (hz : ‖z‖ ≤ 1) :
    Moment.Test B q (fun w => P.test z w / P.toll B C) := by
  obtain ⟨hb,hd⟩ := h e z hz
  have hp := e.positive
  have hs := e.fast
  have hu := e.unit
  have hc := zero_lt_one.trans_le hC
  have ht := e.toll_pos hC
  refine ⟨fun x hx => e.test_localized z (fun he => hx (by simp [he])),fun y => ?_,?_⟩
  · rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
    linarith only [hb y,e.toll_le hC,hc]
  intro y w
  let v := (1+B/(P.side*P.speed))*(dist y w/B)
  have hv : 0 ≤ v := by unfold v; positivity
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht,toll,
    mul_comm _ (2*C*_),mul_assoc (2*C),← Real.mul_rpow (by positivity) (by positivity)]
  change _ ≤ 2*C*v^(1/8:ℝ)
  rcases le_total 1 v with h₁|h₁
  · refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_rpow h₁ (by norm_num)))
    linarith only [abs_sub (P.test z y) (P.test z w),hb y,hb w]
  refine (hd y w).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (self_le_rpow_of_le_one hv h₁ (by norm_num : (1:ℝ)/8 ≤ 1)) (by positivity)))
  have he : (P.side*P.speed)⁻¹ * ‖y-w‖ ≤ v := by
    unfold v
    rw [dist_eq_norm]
    field_simp
    linarith only [mul_nonneg (mul_pos hp hs).le (norm_nonneg (y-w))]
  linarith only [mul_le_mul_of_nonneg_left he hc.le,mul_nonneg hc.le hv]

end Regular
end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
