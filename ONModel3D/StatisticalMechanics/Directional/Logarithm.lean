module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Logarithmic bounds for the one-site conditional densities in
ising-ii/random.md, line 112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {x y p b t : ℝ}

theorem log_le_price (hp : 0 < p) (hx : Real.exp (-b) * p ≤ x)
    (hy : Real.exp (-b) * p ≤ y) (ht : |x - y| ≤ Real.exp b * p * t) :
    |Real.log x - Real.log y| ≤ Real.exp (2 * b) * t := by
  have hl := mul_pos (Real.exp_pos (-b)) hp
  have bound {u v : ℝ} (hu : Real.exp (-b) * p ≤ u) (hv : Real.exp (-b) * p ≤ v) :
      Real.log u - Real.log v ≤ |u - v| / (Real.exp (-b) * p) := by
    have hv' := hl.trans_le hv
    rw [← Real.log_div (hl.trans_le hu).ne' hv'.ne']
    calc
      _ ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos (hl.trans_le hu) hv')
      _ = (u - v) / v := by rw [sub_div, div_self hv'.ne']
      _ ≤ |u - v| / v := div_le_div_of_nonneg_right (le_abs_self _) hv'.le
      _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hl hv
  refine (abs_sub_le_iff.mpr ⟨bound hx hy, by rw [abs_sub_comm]; exact bound hy hx⟩).trans ?_
  apply (div_le_iff₀ hl).mpr
  refine ht.trans_eq ?_
  rw [mul_right_comm _ t, ← mul_assoc, ← Real.exp_add, show 2 * b + -b = b by ring]

theorem log_le_double (hp : 0 < p) (hx : x ∈ Set.Icc (Real.exp (-b) * p) (Real.exp b * p))
    (hy : y ∈ Set.Icc (Real.exp (-b) * p) (Real.exp b * p)) :
    |Real.log x - Real.log y| ≤ 2 * b := by
  have hl := mul_pos (Real.exp_pos (-b)) hp
  have bound {u v : ℝ} (hu : u ∈ Set.Icc (Real.exp (-b) * p) (Real.exp b * p))
      (hv : Real.exp (-b) * p ≤ v) : Real.log u - Real.log v ≤ 2 * b := by
    refine (sub_le_sub (Real.log_le_log (hl.trans_le hu.1) hu.2) (Real.log_le_log hl hv)).trans_eq ?_
    rw [Real.log_mul (Real.exp_pos b).ne' hp.ne', Real.log_mul (Real.exp_pos (-b)).ne' hp.ne',
      Real.log_exp, Real.log_exp]
    ring
  exact abs_sub_le_iff.mpr ⟨bound hx hy.1, bound hy hx.1⟩

end QFTModel.ONModel3D.StatisticalMechanics.Directional
