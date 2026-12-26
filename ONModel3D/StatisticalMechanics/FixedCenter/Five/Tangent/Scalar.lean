module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Increment
import Mathlib.Tactic

/-! A single dimension-free coefficient for the three quadratic error estimates. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate

variable {X W Y H R m h b σ : ℝ}

def charge : ℝ := 12 + 12 * (2 * bound) ^ 2

theorem charge_nonneg : 0 ≤ charge := by unfold charge; positivity

theorem charge_move (hm : 0 ≤ m) (hmR : m ≤ 3 * R) (hY : 0 ≤ Y) (hX : X ≤ h ^ 2 * Y) :
    m * (2 * X) ≤ charge * R * h ^ 2 * Y := by
  have hR : 0 ≤ R := by linarith
  calc
    _ ≤ m * (2 * (h ^ 2 * Y)) := by gcongr
    _ ≤ 3 * R * (2 * (h ^ 2 * Y)) := by gcongr
    _ = 6 * R * h ^ 2 * Y := by ring
    _ ≤ _ := by gcongr; unfold charge; linarith [sq_nonneg (2 * bound)]

theorem charge_thermal (hR : 0 ≤ R) (hY : 0 ≤ Y) (hW : 0 ≤ W) (hσ : 0 < σ) :
    R * 2 * W ≤ charge * R * σ ^ 2 * (Y + W / σ ^ 2) := by
  have hc := charge_nonneg
  calc
    _ = 2 * R * W := by ring
    _ ≤ charge * R * W := by gcongr; unfold charge; linarith [sq_nonneg (2 * bound)]
    _ = charge * R * σ ^ 2 * (W / σ ^ 2) := by field_simp
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hY

theorem charge_jac (hm : 0 ≤ m) (hmR : m ≤ 3 * R) (hY : 0 ≤ Y) (hX : X ≤ h ^ 2 * Y)
    (hH : 0 ≤ H) (hh : 0 < h) (hhb : h ≤ b) :
    m * (2 * H + 2 * scale b ^ 2 * (2 * X)) ≤ charge * R * (Y + H) := by
  have hb := hh.trans_le hhb
  have hR : 0 ≤ R := by linarith
  have hx : X ≤ b ^ 2 * Y := hX.trans (by gcongr)
  calc
    _ ≤ m * (2 * H + 2 * scale b ^ 2 * (2 * (b ^ 2 * Y))) := by gcongr
    _ ≤ 3 * R * (2 * H + 2 * scale b ^ 2 * (2 * (b ^ 2 * Y))) := by gcongr
    _ = (12 * (2 * bound) ^ 2) * R * Y + 6 * R * H := by
      unfold scale
      field_simp
      ring
    _ ≤ charge * R * Y + charge * R * H := by
      gcongr <;> unfold charge <;> linarith [sq_nonneg (2 * bound)]
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
