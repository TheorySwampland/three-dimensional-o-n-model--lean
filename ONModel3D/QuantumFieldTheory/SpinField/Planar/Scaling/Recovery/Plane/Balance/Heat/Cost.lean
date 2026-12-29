module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each term in a normalized heat expansion is bounded both by one
and by its heat weight times the allowed exponential growth. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat

open Finset

private theorem term_cost {C ε s d a z : ℝ} (hs : 0 < s) (ht : 2*s ≤ 1)
    (hC : 2*C*s ≤ ε) (hd : 0 ≤ d) (ha : 0 ≤ a) (hz : z ≤ 1)
    (hb : z ≤ √a * Real.exp (C*d)) :
    z ≤ Real.exp (ε*d) * a^s := by
  by_cases h : z ≤ 0
  · exact h.trans (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ha _))
  have hp : 0 ≤ z := (lt_of_not_ge h).le
  have hsp : 0 ≤ 2*s := mul_nonneg (by norm_num) hs.le
  have hexp : Real.exp ((C*d)*(2*s)) ≤ Real.exp (ε*d) := by
    apply Real.exp_le_exp.mpr
    calc
      _ = (2*C*s)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hd
  calc
    z ≤ z^(2*s) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hp hz hsp ht
    _ ≤ (√a * Real.exp (C*d))^(2*s) := Real.rpow_le_rpow hp hb hsp
    _ = a^s * Real.exp ((C*d)*(2*s)) := by
      rw [Real.mul_rpow (Real.sqrt_nonneg a) (Real.exp_pos _).le,Real.sqrt_eq_rpow,
        ← Real.rpow_mul ha,← Real.exp_mul,show (1/2:ℝ)*(2*s) = s by ring]
    _ ≤ a^s * Real.exp (ε*d) := mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg ha _)
    _ = _ := mul_comm _ _

theorem cost {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) :
    ∃ s > (0:ℝ), ∀ {d : ℝ}, 0 ≤ d → ∀ {J : Type*} (S : Finset J) (α z : J → ℝ),
      (∀ i ∈ S, 0 ≤ α i) → (∀ i ∈ S, z i ≤ 1) →
      (∀ i ∈ S, z i ≤ √(α i) * Real.exp (C*d)) →
      (∑ i ∈ S, z i) ≤ Real.exp (ε*d) * ∑ i ∈ S, (α i)^s := by
  let r := 2*C+1
  have hr : 0 < r := by dsimp only [r]; linarith
  let s := min (1/4:ℝ) (ε/r)
  have hs : 0 < s := lt_min (by norm_num) (div_pos hε hr)
  have hquarter : s ≤ 1/4 := min_le_left _ _
  have hsmall : 2*s ≤ 1 := by linarith
  have hbound : 2*C*s ≤ ε := by
    calc
      _ ≤ r*s := mul_le_mul_of_nonneg_right (by dsimp only [r]; linarith) hs.le
      _ ≤ r*(ε/r) := mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
      _ = ε := by field_simp
  refine ⟨s,hs,?_⟩
  intro d hd J S α z ha hz hb
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => term_cost hs hsmall hbound hd (ha i hi) (hz i hi) (hb i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat
end
