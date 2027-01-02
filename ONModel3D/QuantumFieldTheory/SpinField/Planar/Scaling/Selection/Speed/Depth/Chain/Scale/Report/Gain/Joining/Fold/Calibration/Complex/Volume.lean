module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Slots
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! One slot occupies at least two units of the terminal volume. The remaining factor pays for complexifying the real pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset Real
open scoped Classical

variable {L : Finset SlotIndex} {H a : ℝ} {m : ℕ}

theorem Complete.twice_card (h : Complete H L) : 2*L.card ≤ volume L := by
  calc
    2*L.card = ∑ _i ∈ L, 2 := by simp [mul_comm]
    _ ≤ volume L := sum_le_sum fun i hi =>
      Nat.add_le_add (h i hi).1 (card_pos.mpr (h i hi).2.1)

theorem Complete.pays (h : Complete H L) (ha : exp (2*a) ≤ 2) :
    exp a ^ (m + volume L) * (2:ℝ)^L.card ≤
      (2:ℝ)^m * 2^volume L := by
  have hlog : 0 < log 2 := Real.log_pos (by norm_num)
  have hu : 2*a ≤ log 2 := (Real.le_log_iff_exp_le (by norm_num)).mpr ha
  have hh : 2*(L.card:ℝ) ≤ volume L := by exact_mod_cast h.twice_card
  rw [← Real.exp_natCast_mul,← Real.exp_log (by norm_num : (0:ℝ)<2),
    ← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_natCast_mul,← Real.exp_natCast_mul,
    ← Real.exp_add,Real.exp_le_exp,Nat.cast_add]
  linarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) m),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) (volume L)),
    mul_le_mul_of_nonneg_right hh hlog.le,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hlog.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
