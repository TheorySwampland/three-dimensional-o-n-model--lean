module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Mean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One exponential factor per order leaves spare growth for all strictly lower coefficients. Advancing the physical time costs at least one factor at every order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ]
    {K j k h i n : ℕ} {a δ P C : ℝ}

def level (a : ℝ) (j h : ℕ) := exp (a * ((h:ℝ)+1)*j)

theorem level_pos (a : ℝ) (j h : ℕ) : 0 < level a j h := Real.exp_pos _

theorem level_ge (ha : 0 ≤ a) (j h : ℕ) :
    exp (a*j) ≤ level a j h := by
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact le_mul_of_one_le_right ha (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem level_one (ha : 0 ≤ a) (j h : ℕ) : 1 ≤ level a j h :=
  (Real.one_le_exp_iff.mpr (mul_nonneg ha (Nat.cast_nonneg _))).trans (level_ge ha ..)

theorem increase (ha : 0 ≤ a) (hh : i < h) (j : ℕ) :
    level a j i ≤ exp (-(a*j)) * level a j h := by
  rw [level,level,← Real.exp_add,Real.exp_le_exp]
  have hi : (i:ℝ) + 1 ≤ h := by exact_mod_cast hh
  linarith only [mul_le_mul_of_nonneg_left hi (mul_nonneg ha (Nat.cast_nonneg (α := ℝ) j))]

theorem earlier (ha : 0 ≤ a) (hj : 1 ≤ j) (h : ℕ) :
    level a (j-1) h ≤ exp (-a) * level a j h := by
  rw [level,level,← Real.exp_add,Real.exp_le_exp,Nat.cast_sub hj,Nat.cast_one]
  linarith only [mul_nonneg ha (Nat.cast_nonneg (α := ℝ) h)]

def slack (a : ℝ) := (1-exp (-a))/20

theorem slack_pos (ha : 0 < a) : 0 < slack a :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))) (by norm_num)

theorem slack_small (a : ℝ) : slack a ≤ 1/20 := by
  unfold slack
  linarith only [Real.exp_pos (-a)]

theorem absorb (ha : 0 < a) (hC : 1 ≤ C)
    (h : P ≤ exp (-a)*C + 10*slack a + 8*slack a*P) :
    P ≤ C := by
  by_contra! hp
  have h₀ := slack_pos ha
  have h₁ := mul_le_mul_of_nonneg_left (hC.trans hp.le) h₀.le
  have h₂ := mul_lt_mul_of_pos_left hp (Real.exp_pos (-a))
  unfold slack at h h₁
  linarith only [hp,h₁,h₂,h,hC,(show 0 < (1-exp (-a))/20 from h₀)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
