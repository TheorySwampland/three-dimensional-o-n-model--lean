module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Inverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Use one fixed polynomial in the sparse-law price and the inverse of the actual reference at each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base

open Filter Finset PowerSeries Reference WordJet
open Real (exp)
open scoped Classical Topology

variable {j K k i s h d n m : ℕ} {M D A₀ ε C₀ : ℝ}

def power (k : ℕ) := 1+((1+(7*(k+1)+1))*k+1)

theorem charge (hm : 2 ≤ M) (h : D ≤ M^n) :
    1+D ≤ M^(n+1) := by
  have h₁ : 1 ≤ M := le_trans (by norm_num) hm
  rw [pow_succ]
  refine (add_le_add (one_le_pow₀ (n := n) h₁) h).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hm (pow_nonneg (zero_le_one.trans h₁) _)

theorem fee (hm : 2 ≤ M) (hr : Profile.rootCost k ≤ M) :
    Panel.fee k (M^3) M ≤ M^power k := by
  have hM : 0 < M := lt_of_lt_of_le (by norm_num) hm
  have hR : 0 ≤ Profile.rootCost k := (by norm_num : (0:ℝ) ≤ 4).trans (Profile.four_le k)
  have hh : 1+M^2*M^3 ≤ M^(2+3+1) := charge hm (pow_add ..).symm.le
  have ht : Profile.rootCost k*(1+M^2*M^3) ≤ M^7 :=
    (mul_le_mul hr hh (by positivity) hM.le).trans_eq (pow_succ' M 6).symm
  let Y := (Profile.rootCost k * (1 + M^2 * M^3))^(k+1)
  have hu : 1+Y ≤ M^(7*(k+1)+1) := charge hm
    ((pow_le_pow_left₀ (by positivity) ht _).trans_eq (pow_mul ..).symm)
  have hv : 2*(1+Y) ≤ M^(1+(7*(k+1)+1)) := by
    rw [pow_add,pow_one]
    exact mul_le_mul hm hu (by unfold Y; positivity) hM.le
  rw [Panel.fee,power,pow_add M 1,pow_one,pow_succ M (_*k),pow_mul M _ k]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pow_le_pow_left₀ (by unfold Y; positivity) hv _) hm
      (by norm_num) (by positivity)) hM.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Base
end
