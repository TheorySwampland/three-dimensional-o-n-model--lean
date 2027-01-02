module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Phase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Select a single small signed radius for every occupied cell without introducing a depth-dependent price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Network Real
open Lag.Puncture
variable {κ : Type} {L W : ℝ}

def tick (F : Flow.Frame κ) (L W : ℝ) : ℤ :=
  -(⌈((L+3)/log F.period)*W⌉₊ : ℤ)

def tickCost (F : Flow.Frame κ) (L : ℝ) := (L+3)/log F.period+1

theorem tick_bound (F : Flow.Frame κ) (hL : 0 ≤ L) (hW : 1 ≤ W) :
    ((tick F L W).natAbs:ℝ) ≤ tickCost F L * W := by
  have hw := zero_le_one.trans hW
  have hp := Real.log_pos F.period_gt
  simp only [tick,Int.natAbs_neg,Int.natAbs_natCast,tickCost,add_mul,one_mul]
  have hh := (Nat.ceil_lt_add_one
    (show 0 ≤ ((L+3)/log F.period)*W by positivity)).le
  exact hh.trans (add_le_add le_rfl hW)

theorem tick_small (F : Flow.Frame κ) (L : ℝ) (hW : 1 ≤ W) :
    4*F.period^(tick F L W) ≤ exp (-L*W) := by
  have h₀ : 4 ≤ exp (3*W) := by linarith only [hW,Real.add_one_le_exp (3*W)]
  have hp := Real.log_pos F.period_gt
  have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil (((L+3)/log F.period)*W)) hp.le
  conv_lhs at hh => rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hp.ne']
  refine (mul_le_mul_of_nonneg_right h₀ (zpow_pos F.period_pos _).le).trans ?_
  rw [Tile.period_eq,← Real.exp_add,Real.exp_le_exp,tick,Int.cast_neg,Int.cast_natCast]
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
