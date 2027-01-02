module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Scope.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local addition fee depends logarithmically on the two
radius ratios. Exponentially wide physical bounds therefore cost
a constant times the size of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent

open Network Network.Flow Real
open Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} (F : Frame κ) {B W : ℝ}

def overhead (B : ℝ) := 1 + gapRate F.ratio.val *
  (unitVolume*(log 2+2*B+3)+8*unitVolume*(log 5+2*B))

theorem fee_le (hB : 0 ≤ B) (hW : 1 ≤ W) :
    let R := 2 * exp (2*B*W)
    Room.fee F.ratio.val 1 R R ≤ overhead F B * W := by
  intro R
  have ht := one_le_exp_iff.mpr (mul_nonneg (mul_nonneg zero_le_two hB) (zero_le_one.trans hW))
  have hr : 0 < R := mul_pos zero_lt_two (exp_pos _)
  have h₁ : log R + 3 ≤ (log 2 + 2*B + 3)*W := by
    dsimp only [R]
    rw [log_mul zero_lt_two.ne' (exp_pos _).ne',log_exp]
    linarith only [hW,le_mul_of_one_le_right (log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hW]
  have h₂ : log (1+2*R) ≤ (log 5 + 2*B)*W := by
    have hh : 1+2*R ≤ 5*exp (2*B*W) := by unfold R; linarith only [ht]
    refine (log_le_log (add_pos zero_lt_one (mul_pos zero_lt_two hr)) hh).trans ?_
    rw [log_mul (by norm_num : (5:ℝ) ≠ 0) (exp_pos _).ne',log_exp]
    linarith only [le_mul_of_one_le_right (log_nonneg (by norm_num : (1:ℝ) ≤ 5)) hW]
  rw [Room.fee,Nat.cast_one,one_mul]
  refine (add_le_add hW (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h₁ unitVolume_pos.le)
      (mul_le_mul_of_nonneg_left h₂ (mul_nonneg (by norm_num) unitVolume_pos.le)))
    (gapRate_pos F.ratio.val).le)).trans_eq ?_
  unfold overhead
  ring

theorem factor_le {T r : ℝ} (hT : 0 < T) (hl : exp (-(B*W)) ≤ T*r) :
    2*exp (B*W)/T ≤ 2*exp (2*B*W)*r := by
  rw [div_le_iff₀ hT,mul_assoc (2*exp (2*B*W)),mul_comm r T]
  calc
    2 * exp (B*W) = (2 * exp (2*B*W)) * exp (-(B*W)) := by
      rw [mul_assoc,← exp_add,show 2*B*W + -(B*W) = B*W by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (mul_nonneg zero_le_two (exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Extent
end
