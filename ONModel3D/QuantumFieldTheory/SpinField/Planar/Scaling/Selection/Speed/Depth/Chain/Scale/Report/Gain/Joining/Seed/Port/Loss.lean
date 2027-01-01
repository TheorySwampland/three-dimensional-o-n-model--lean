module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Minimum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absorb the fixed initial radii and the fourfold comparison
charge before choosing the model parameters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open Real (exp)
variable {N m r t : ℕ} {H d : ℝ}

def start (m N : ℕ) := 8*(N+6*(m+9)+2)

def ceiling (m N : ℕ) (H d : ℝ) := 4*(H+1)*exp (d*start m N)

theorem ceiling_pos (hH : 0 ≤ H) : 0 < ceiling m N H d := by
  unfold ceiling
  positivity

theorem start_large (m N : ℕ) : 8 ≤ start m N := by
  unfold start
  omega

theorem close (hH : 0 ≤ H) (hd : 0 < d) (ht : t ≤ start m N) :
    1 ≤ ceiling m N H d * exp (-(d/8*t)) / 4 := by
  rw [ceiling,mul_assoc,← Real.exp_add,mul_assoc,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  refine one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp_iff.mpr ?_)
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht : (t:ℝ) ≤ start m N) hd.le
  linarith only [he,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) t)]

theorem far (hH : 0 ≤ H) (hd : 0 < d) (ht : t ≤ 8*r) :
    H * exp (-(d*r)) ≤ ceiling m N H d * exp (-(d/8*t)) / 4 := by
  rw [ceiling,mul_assoc,← Real.exp_add,mul_assoc,mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by linarith)
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht : (t:ℝ) ≤ (↑(8*r:ℕ):ℝ)) hd.le
  push_cast at he
  linarith only [he,mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (start m N))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
