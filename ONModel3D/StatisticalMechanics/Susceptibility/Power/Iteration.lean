module

public import ONModel3D.StatisticalMechanics.Susceptibility.Power.Box

/-! Dyadic iteration in window (5). A step at small field cost can restart
the induction by bounded doubling. The other steps accumulate an exponential
whose exponent is bounded at the inverse stiffness scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power

open QuantumFieldTheory.SpinField.NonGaussian (betaChi)
open QuantumFieldTheory.SpinField.Critical (slidingConstant slidingConstant_pos)
open Moment (X planar mass Steps)

variable {h C : ℝ}

def start (C : ℝ) := max (X 1) (4 * slidingConstant * C)

theorem start_pos (C : ℝ) : 0 < start C := (X_pos 1).trans_le (le_max_left _ _)

theorem iterate (hC : 0 < C) (hs : Steps C) (hh : 0 < h) (j : ℕ) :
    X (2^j) ≤ start C * (1 + mass h) * Real.exp (C * (2:ℝ)^j * planar betaChi h) := by
  have hm := mass_nonneg hh
  have hp := planar_nonneg hh
  have hb := start_pos C
  have hbase (i : ℕ) : start C * (1 + mass h) ≤
      start C * (1 + mass h) * Real.exp (C * (2:ℝ)^i * planar betaChi h) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  induction j with
  | zero =>
    rw [pow_zero]
    exact (le_max_left _ _).trans ((le_mul_of_one_le_right hb.le
      (le_add_of_nonneg_right hm)).trans (hbase 0))
  | succ j ih =>
    have hr : 1 ≤ (2:ℕ)^j := Nat.one_le_pow j 2 (by decide)
    obtain ⟨small, large⟩ := hs h hh _ hr
    rw [pow_succ']
    rcases le_total (h^2 * (((2:ℕ)^j : ℕ) : ℝ)^3 * X (2^j)) 1 with h₁ | h₁
    · refine (X_double hr).trans (le_trans ?_ (hbase _))
      have hsc := slidingConstant_pos
      refine (mul_le_mul_of_nonneg_left (small h₁) (by positivity : 0 ≤ 4 * slidingConstant)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h₂ := large h₁
    push_cast at h₂
    refine h₂.trans ?_
    have h₃ : 1 + C * (2:ℝ)^j * planar betaChi h ≤ Real.exp (C * (2:ℝ)^j * planar betaChi h) :=
      (add_comm _ _).trans_le (Real.add_one_le_exp _)
    refine (mul_le_mul ih h₃ (by positivity) (by positivity)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, pow_succ']
    congr 2
    ring

/-- Dyadic rounding costs a fixed exponential factor. -/
theorem window (hC : 0 < C) (hs : Steps C) (hh : 0 < h) {R : ℝ}
    (hR : 1 ≤ R) (hr : R * planar betaChi h ≤ 1) :
    ∃ j : ℕ, R ≤ (2:ℝ)^j ∧ X (2^j) ≤ start C * Real.exp (2*C) * (1 + mass h) := by
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near hR one_lt_two
  refine ⟨j+1, hj'.le, (iterate hC hs hh (j+1)).trans ?_⟩
  have hp := planar_nonneg hh
  have hm := mass_nonneg hh
  have hb := start_pos C
  rw [mul_right_comm (start C) (Real.exp _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [pow_succ']
  calc
    _ = (2*C) * ((2:ℝ)^j * planar betaChi h) := by ring
    _ ≤ 2*C := mul_le_of_le_one_right (by positivity)
      ((mul_le_mul_of_nonneg_right hj hp).trans hr)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Power
end
