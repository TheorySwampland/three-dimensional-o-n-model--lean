module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Nearest
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum all active subsets at once. A fixed exponential cost per
active site is allowed, with the same bound for every grid width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open MeasureTheory Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal Topology

variable {C α : ℝ} {m : ℕ}

def term (C α : ℝ) (k : ℕ) := C^k * (k.factorial:ℝ)^(α/3-1)

def budget (C α : ℝ) := ∑' k, term C α k

theorem term_nonneg (hC : 0 ≤ C) (k : ℕ) : 0 ≤ term C α k := by
  unfold term
  positivity

theorem summable (hC : 0 < C) (hu : 2*α < 3) : Summable (term C α) := by
  have ht (n) : 0 < term C α n := by unfold term; positivity
  refine summable_of_ratio_test_tendsto_lt_one zero_lt_one
    (Eventually.of_forall fun n => (ht n).ne') ?_
  have h := ((tendsto_rpow_neg_atTop (show 0 < 1-α/3 by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_add_atTop_nat 1))).const_mul C
  rw [mul_zero] at h
  refine h.congr (fun n => ?_)
  rw [Real.norm_of_nonneg (ht (n+1)).le,Real.norm_of_nonneg (ht n).le]
  simp only [Function.comp_apply,neg_sub,term,
    Nat.factorial_succ,Nat.cast_mul,Real.mul_rpow (by positivity : 0 ≤ (↑(n+1) : ℝ))
      (by positivity : 0 ≤ (n.factorial:ℝ)),pow_succ]
  field_simp

def chargeSet (C α : ℝ) (s : Finset (Grid m)) :=
  ∏ i ∈ s, (C / (width m:ℝ)^3) * (nearest (gap m) s i)^(-α)

theorem grid_total (hC : 0 < C) (hα : 0 ≤ α) (hu : 2*α < 3) (A : Finset (Grid m)) :
    ∑ s ∈ A.powerset, chargeSet C α s ≤ budget (C * rate 27 α) α := by
  have hp := mul_pos hC (rate_pos (by norm_num : (0:ℝ) ≤ 27) hu)
  rw [sum_powerset]
  refine le_trans ?_ ((summable hp hu).sum_le_tsum (range (A.card+1))
    (fun k _ => term_nonneg hp.le k))
  refine sum_le_sum fun k _ => ?_
  rw [term,mul_pow,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (grid_nearest hα hu A k) (pow_nonneg hC.le _))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun s hs => ?_)
  rw [chargeSet,prod_mul_distrib,prod_const,(mem_powersetCard.mp hs).2,div_eq_mul_inv,mul_pow,
    mul_assoc]

theorem cube_total (hC : 0 < C) (hα : 0 ≤ α) (hu : 2*α < 3) :
    (∑' k : ℕ, ENNReal.ofReal (C^k / (k.factorial:ℝ)) *
      ∫⁻ x : Points k, ENNReal.ofReal (∏ i, distance x i ^ (-α)) ∂Measure.pi (fun _ => cube)) ≤
      ENNReal.ofReal (budget (C * rate 8 α) α) := by
  have hp := mul_pos hC (rate_pos (by norm_num : (0:ℝ) ≤ 8) hu)
  rw [budget,ENNReal.ofReal_tsum_of_nonneg (term_nonneg hp.le) (summable hp hu)]
  refine tsum_le_tsum fun k => ?_
  refine (mul_le_mul_right (cube_nearest hα hu k) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [term,Real.rpow_sub (by positivity : 0 < (k.factorial:ℝ)),Real.rpow_one,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
