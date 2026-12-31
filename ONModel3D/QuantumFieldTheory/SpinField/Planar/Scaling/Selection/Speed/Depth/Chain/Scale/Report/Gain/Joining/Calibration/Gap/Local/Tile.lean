module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Reserve
import Mathlib.Tactic.FieldSimp

/-! Match a local menu to a parent grid using only the odd widths.
An input at depth a has relative size B to the power minus a.
After composition it occupies exactly one child slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local

open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {m q n a w : ℕ} {B t r : ℝ}

structure Tile (B : ℝ) (q a w : ℕ) : Prop where
  base : 1 < B
  room : w ≤ a
  width_eq : (width q:ℝ) = B^(a-w)

namespace Tile

variable (h : Tile B q a w)

include h in
theorem factor (m : ℕ) :
    B^a / (width m:ℝ) * (B^w)⁻¹ = (width q:ℝ) / width m := by
  have he : B^a = B^(a-w)*B^w := by rw [← pow_add,Nat.sub_add_cancel h.room]
  rw [h.width_eq,he,div_mul_eq_mul_div,mul_assoc,mul_inv_cancel₀
    (pow_pos (zero_lt_one.trans h.base) w).ne',mul_one]

include h in
theorem position (m : ℕ) (x z : Site) :
    (B^a / (width m:ℝ)) • ((B^w)⁻¹ • Stair.point q z) + Stair.point m x =
      Stair.point m (x+z) := by
  have hq : 0 < (width q:ℝ) := Nat.cast_pos.mpr (width_pos q)
  rw [smul_smul,h.factor,Stair.point,Stair.point,Stair.point,map_add,smul_add,smul_smul,
    div_eq_inv_mul,mul_assoc,mul_inv_cancel₀ hq.ne',mul_one,add_comm]

theorem unit (m : ℕ) (hB : 1 < B) (hn : n ≤ a) :
    B^a / (width m:ℝ) * ((B^n)⁻¹ * (B^(a-n))⁻¹) = (width m:ℝ)⁻¹ := by
  have he : B^n * B^(a-n) = B^a := by rw [← pow_add,Nat.add_sub_of_le hn]
  rw [mul_comm (B^n)⁻¹,← mul_inv_rev,he,div_eq_inv_mul,mul_assoc,
    mul_inv_cancel₀ (pow_pos (zero_lt_one.trans hB) _).ne',mul_one]

include h in
theorem close (m : ℕ) (x : Site) {z : Site} (hz : z ∈ box q) :
    ‖Stair.point m (x+z) - Stair.point m x‖ < B^a / (width m:ℝ) := by
  have hh := Critical.mem_box_norm.mp hz
  have hk : (q:ℝ) < width q := Nat.cast_lt.mpr (by unfold width; omega)
  have hp := hk.trans_le (h.width_eq.le.trans (pow_le_pow_right₀ h.base.le (Nat.sub_le a w)))
  rw [Stair.point,Stair.point,← smul_sub,← map_sub,add_sub_cancel_left]
  change ‖Stair.point m z‖ < _
  rw [Stair.norm_point]
  exact div_lt_div_of_pos_right (hh.trans_lt hp) (Nat.cast_pos.mpr (width_pos m))

end Tile
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local
end
