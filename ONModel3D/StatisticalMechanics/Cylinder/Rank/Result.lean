module

public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Lower
public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Scale
import Mathlib.Tactic

/-! Two-sided degree estimates and the square root cutoff for bounded collective energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank

open Finset
open scoped ComplexConjugate

variable {N d : ℕ+} {n : ℕ} {R : Action N d} {c : ℝ}

variable {L : ℕ+} {T : ℝ}

/-- Coefficient of the square root cutoff for types with Casimir at most T times the width. -/
def factor (N : ℕ+) (T : ℝ) : ℝ := N.val + Real.sqrt (N.val * T)

theorem factor_pos (N : ℕ+) (T : ℝ) : 0 < factor N T := by
  have hN : (0:ℝ) < N.val := by exact_mod_cast N.property
  exact add_pos_of_pos_of_nonneg hN (Real.sqrt_nonneg _)

theorem degree_of_casimir (hR : IsType R) (hc : HasCasimir R c) :
    DegreeLE R (factor N c) := by
  rw [Degree.degreeLE_iff hR, factor]
  have hN := Nat.cast_nonneg (α := ℝ) N.val
  have hp := Casimir.nonneg hR hc
  have hs := Real.sqrt_nonneg (N.val * c)
  by_cases h : (Degree.least hR : ℝ) ≤ N.val
  · exact h.trans (le_add_of_nonneg_right hs)
  have hn : 0 ≤ (Degree.least hR : ℝ) - N.val := sub_nonneg.mpr (le_of_not_ge h)
  have he : ((Degree.least hR : ℝ) - N.val) ^ 2 ≤ (Real.sqrt (N.val * c)) ^ 2 := by
    rw [Real.sq_sqrt (mul_nonneg hN hp)]
    linarith [lower hR hc, mul_nonneg hN hn]
  linarith [(sq_le_sq₀ hn hs).mp he]

theorem degree_of_le (hR : IsType R) (hc : HasCasimir R c) (ht : 0 ≤ T)
    (he : c ≤ T * L.val) : DegreeLE R (factor N T * Real.sqrt L.val) := by
  have hL : (1 : ℝ) ≤ L.val := by exact_mod_cast L.property
  have hN := Nat.cast_nonneg (α := ℝ) N.val
  rw [Degree.degreeLE_iff hR]
  refine ((Degree.degreeLE_iff hR).mp (degree_of_casimir hR hc)).trans ?_
  unfold factor
  rw [add_mul, ← Real.sqrt_mul (mul_nonneg hN ht), mul_assoc]
  exact add_le_add (le_mul_of_one_le_right hN (Real.one_le_sqrt.mpr hL))
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he hN))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rank
end
