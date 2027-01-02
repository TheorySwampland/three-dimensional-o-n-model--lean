module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The number of marks grows with the logarithmic window. Keep the exponential cost per mark fixed before choosing the small radius for the given depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee

open Real WordJet PowerSeries
open Density.Still (charge)

variable {n j k M A : ℕ} {J K W ε X D t : ℝ}

def weight (K X : ℝ) := 2+K*X

def group (J X : ℝ) := 10+J*X

def total (J K X : ℝ) := weight K X + group J X

theorem weight_nonneg (hK : 1 ≤ K) (hX : 1 ≤ X) : 0 ≤ weight K X := by
  unfold weight
  positivity

theorem total_le (hJ : 1 ≤ J) (hK : 1 ≤ K) (hX : 1 ≤ X) : 1 ≤ total J K X := by
  unfold total group
  linarith only [weight_nonneg hK hX,mul_nonneg (zero_le_one.trans hJ) (zero_le_one.trans hX)]

theorem powers (hK : 1 ≤ K) (h : (n:ℝ) ≤ X*W) : K^n ≤ exp (K*X*W) := by
  have hp := zero_le_one.trans hK
  refine (pow_le_pow_left₀ hp ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) n).trans ?_
  rw [← exp_natCast_mul,exp_le_exp,mul_comm (n:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left h hp

theorem multiplier (hK : 1 ≤ K) (hn : ((n+1:ℕ):ℝ) ≤ X*W)
    (he : ε*j ≤ W) (hD : D ≤ exp W) {v : Direction}
    (hv : testNorm k 1 v ≤ D*exp (ε*j)*K^(n+1)) :
    testNorm k 1 (C (1/2:ℝ)*v) ≤ exp (weight K X*W) := by
  rw [test_scale]
  refine (mul_le_of_le_one_left (apply_nonneg ..) (by norm_num)).trans (hv.trans ?_)
  refine (mul_le_mul (mul_le_mul hD (exp_le_exp.mpr he) (exp_pos _).le (exp_pos _).le)
    (powers hK hn) (pow_nonneg (zero_le_one.trans hK) _) (by positivity)).trans_eq ?_
  rw [← exp_add,← exp_add,weight]
  congr 1
  ring

theorem joint (hJ : 1 ≤ J) (hn : ((n+1:ℕ):ℝ) ≤ X*W) (he : ε*j ≤ W) :
    exp (4*ε*j)*charge J (6*ε) j n ≤ exp (group J X*W) := by
  have hv := powers hJ ((Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n)).trans hn)
  rw [charge,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp,group]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Fee
end
