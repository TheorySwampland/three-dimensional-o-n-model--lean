module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Shadows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The loss on a batch is independent of the radius once the
coefficient of the initial exponential is fixed. Make the parameter
small only after the overlap count of that radius is known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Real (exp log)

namespace Physical

def loss (B : ℝ) := log (1+B) + 2

variable {n d M : ℕ} {δ C ε B : ℝ}

theorem loss_nonneg (hB : 0 ≤ B) : 0 ≤ loss B :=
  add_nonneg (Real.log_nonneg (le_add_of_nonneg_right hB)) (by norm_num)

theorem price_bound (hB : 0 ≤ B) (hn : 1 ≤ n) (hM : d ≤ M*n)
    (hc : 0 ≤ C) (ht : C*M ≤ 1) (hd : δ ≤ B*exp n) :
    exp (C*d) * (1+δ) ≤ exp (loss B*n) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx : C * d ≤ (n:ℝ) := by
    have he : (d:ℝ) ≤ M*(n:ℝ) := by exact_mod_cast hM
    exact (mul_le_mul_of_nonneg_left he hc).trans (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) ht)
  have hu := le_mul_of_one_le_right (Real.log_nonneg (le_add_of_nonneg_right hB)) hp
  calc
    _ ≤ exp (C*d) * ((1+B)*exp n) := by
      rw [add_mul,one_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)) hd) (Real.exp_pos _).le
    _ = exp (C*d + (log (1+B) + n)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr (by unfold loss; linarith only [hx,hu])

def allowance (M : ℕ) (ε : ℝ) := min (1:ℝ) (log (1+ε)) / (M+1)

theorem allowance_pos (M : ℕ) (hε : 0 < ε) : 0 < allowance M ε :=
  div_pos (lt_min zero_lt_one (Real.log_pos (lt_add_of_pos_right _ hε))) (by positivity)

theorem allowance_unit (heps : 0 ≤ ε) (hc : 0 ≤ C) (ht : C ≤ allowance M ε) :
    C*M ≤ 1 ∧ exp (C*M) - 1 ≤ ε := by
  have he := (le_div_iff₀ (by positivity : (0:ℝ) < M+1)).mp ht
  have hm := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc).trans he
  have hε : 0 < 1+ε := by positivity
  exact ⟨hm.trans (min_le_left _ _),sub_le_iff_le_add'.mpr
    ((Real.exp_le_exp.mpr (hm.trans (min_le_right _ _))).trans_eq (Real.exp_log hε))⟩

theorem single_price (he : 0 ≤ ε) (hc : 0 ≤ C) (ht : C ≤ allowance M ε) (hd : d ≤ M) :
    exp (C*d) - 1 ≤ ε := by
  exact (sub_le_sub_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hc)) _).trans (allowance_unit he hc ht).2

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
