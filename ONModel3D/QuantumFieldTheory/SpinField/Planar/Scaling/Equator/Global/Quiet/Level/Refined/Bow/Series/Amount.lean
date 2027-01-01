module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Sum a price at dyadic levels. The gain over a linear
estimate makes the total independent of the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series

open Set Real Finset

def cost (D h σ : ℝ) (j : ℕ) := D*(h/(2:ℝ)^j)^(1+σ)
def amount (D h σ : ℝ) (j : ℕ) := 2^j*cost D h σ j
def factor (σ : ℝ) := 1 - ((2:ℝ)^σ)⁻¹

variable {D h σ : ℝ}

theorem factor_pos (hs : 0 < σ) : 0 < factor σ := by
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀
    (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hs))

theorem ratio (D : ℝ) (hh : 0 < h) (σ : ℝ) (j : ℕ) :
    amount D h σ (j+1) = amount D h σ j * ((2:ℝ)^σ)⁻¹ := by
  have hp : 0 < (2:ℝ)^σ := by positivity
  unfold amount cost
  rw [pow_succ,← div_div,Real.div_rpow (by positivity) zero_le_two,
    Real.rpow_add two_pos,Real.rpow_one]
  field_simp

theorem sum_formula (D : ℝ) (hh : 0 < h) (σ : ℝ) (k : ℕ) :
    (∑ j ∈ range k, amount D h σ j) * factor σ =
      D*h^(1+σ) - amount D h σ k := by
  induction k with
  | zero => simp [amount,cost]
  | succ k ih =>
    rw [sum_range_succ,add_mul,ih,ratio D hh]
    unfold factor
    ring

theorem amount_nonneg (hd : 0 < D) (hh : 0 < h) (σ : ℝ) (j : ℕ) :
    0 ≤ amount D h σ j := by unfold amount cost; positivity

theorem sum_bound (hd : 0 < D) (hh : 0 < h) (hs : 0 < σ) (k : ℕ) :
    (∑ j ∈ range k, amount D h σ j) ≤ D / factor σ * h^(1+σ) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (factor_pos hs),sum_formula D hh]
  exact sub_le_self _ (amount_nonneg hd hh σ k)

theorem amount_bound (hd : 0 < D) (hh : 0 < h) (hs : 0 < σ) (k : ℕ) :
    amount D h σ k ≤ D*h^(1+σ) := by
  have hi : 0 ≤ ∑ j ∈ range k, amount D h σ j :=
    sum_nonneg fun j _ => amount_nonneg hd hh σ j
  linarith only [sum_formula D hh σ k,mul_nonneg hi (factor_pos hs).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series
end
