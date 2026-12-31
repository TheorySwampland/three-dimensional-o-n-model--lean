module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The interpolation cost of each logarithmic power is finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection

open Real

def cost (m : ℕ) (t : ℝ) := (4*t)^m + m.factorial

def term (m n : ℕ) := cost m (2*((n:ℝ)+1)) * (7*exp (-(n:ℝ)))

def budget (m : ℕ) := cost m 1 * 2 + ∑' n, term m n

theorem nonneg (m n : ℕ) : 0 ≤ term m n := by unfold term cost; positivity

theorem summable (m : ℕ) : Summable (term m) := by
  have he : ‖exp (-1)‖ < 1 := by
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_lt_one_iff]
    norm_num
  have h₀ : Summable (fun n : ℕ => (n:ℝ)^m * exp (-1)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one m he
  have hp := (summable_nat_add_iff 1).mpr h₀
  have hg := summable_geometric_of_norm_lt_one he
  refine ((hp.mul_left (7 * (8:ℝ)^m * exp 1)).add
    (hg.mul_left (7*(m.factorial:ℝ)))).congr fun n => ?_
  have h : exp (-(n:ℝ)) = exp (-1)^n := by rw [← Real.exp_natCast_mul,mul_neg,mul_one]
  have hh : exp (-1) = (exp 1)⁻¹ := exp_neg 1
  rw [term,cost,h,pow_succ,Nat.cast_add,Nat.cast_one,hh,
    show 4 * (2*((n:ℝ)+1)) = 8*((n:ℝ)+1) by ring,mul_pow]
  field_simp

theorem budget_nonneg (m : ℕ) : 0 ≤ budget m := by
  unfold budget
  exact add_nonneg (by unfold cost; positivity) (tsum_nonneg (nonneg m))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection
