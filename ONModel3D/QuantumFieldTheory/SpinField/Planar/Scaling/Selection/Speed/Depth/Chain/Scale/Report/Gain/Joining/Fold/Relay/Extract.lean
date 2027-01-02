module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Rated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Read every retained coefficient from one common radius, with no loss for the constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet Real

theorem extract {ε : ℝ} (hε : 0 < ε) (k j : ℕ) {l : ℕ} (hl : l ≤ k) (v : Direction) :
    |coeff l v| ≤ exp (ε*j) * testNorm k (Arm.test ε k j) v := by
  have hb := coeff_le_radius realNorm k (Arm.test ε k j) hl v
  rw [realNorm_eq,abs_of_pos (show 0 < Arm.test ε k j from exp_pos _)] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  rw [mul_left_comm,Arm.test,← exp_natCast_mul,← exp_add]
  refine le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr ?_)
  have h : (l:ℝ) * (ε/(k+1:ℝ)) ≤ ε := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hε,mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl) hε.le]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
