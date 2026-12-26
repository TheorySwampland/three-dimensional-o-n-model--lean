module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-! The common range of time scales in disorder/slice.md and
disorder/gap.md (10). Rounding the lower endpoint up costs at most one
doubling, leaving room for at least log s / 100 integer exponents. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale

open Finset

theorem dyadic_interval {s : ℝ} (hp : 0 < s) (hs : 100 ≤ Real.log s) :
    ∃ a b : ℕ, a < b ∧ Real.log s / 100 ≤ ((Ico a b).card : ℝ) ∧
      ∀ j ∈ Ico a b, 2 ≤ (2 : ℕ) ^ j ∧
        s ^ (24/25 : ℝ) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ s ^ (49/50 : ℝ) := by
  have hl : 0 < Real.log s := by linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h₂' : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  let t := 24/25 * Real.log s / Real.log 2
  let a := ⌈t⌉₊
  let m := ⌈Real.log s / 100⌉₊
  have ht : 0 < t := by unfold t; positivity
  have ha : 0 < a := Nat.cast_pos (α := ℝ) |>.mp (ht.trans_le (Nat.le_ceil _))
  have hm : 0 < m := Nat.cast_pos (α := ℝ) |>.mp
    ((by positivity : 0 < Real.log s / 100).trans_le (Nat.le_ceil _))
  refine ⟨a, a + m, by omega, ?_, fun j hj => ?_⟩
  · rw [Nat.card_Ico, Nat.add_sub_cancel_left]
    exact Nat.le_ceil _
  have hj₁ := (mem_Ico.mp hj).1
  have hj₂ := (mem_Ico.mp hj).2
  have hlow : 24/25 * Real.log s ≤ (j : ℝ) * Real.log 2 :=
    (div_le_iff₀ h₂).mp ((Nat.le_ceil t).trans (Nat.cast_le.mpr hj₁))
  have hhigh : (j : ℝ) * Real.log 2 ≤ 49/50 * Real.log s := by
    have hja : (j : ℝ) + 1 ≤ a + (m : ℝ) := by exact_mod_cast (show j + 1 ≤ a + m from hj₂)
    have hjt : (j : ℝ) ≤ t + (1 + Real.log s / 100) := by
      have hau : (a : ℝ) < t + 1 := Nat.ceil_lt_add_one ht.le
      have hmu : (m : ℝ) < Real.log s / 100 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_right hjt h₂.le).trans ?_
    rw [add_mul, show t * Real.log 2 = 24/25 * Real.log s from div_mul_cancel₀ _ h₂.ne']
    exact (add_le_add_right (mul_le_of_le_one_right (by positivity) h₂') _).trans
      (by linarith)
  refine ⟨by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j by omega),
    (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_,
    (Real.log_le_log_iff (by positivity) (by positivity)).mp ?_⟩
  · rw [Real.log_rpow hp, Real.log_pow]
    exact hlow
  rw [Real.log_rpow hp, Real.log_pow]
  exact hhigh

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Scale
