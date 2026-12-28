module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Height
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-! The reciprocal power 7/2 over integer triples is dominated by a product of three one-dimensional sums. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}

def axialMajorant (j : ℤ) := (max 1 |(j:ℝ)|) ^ (-(7/6 : ℝ))

theorem axialMajorant_nonneg (j : ℤ) : 0 ≤ axialMajorant j := by
  unfold axialMajorant
  positivity

theorem summable_axialMajorant : Summable axialMajorant := by
  have ha := Real.summable_abs_int_rpow (by norm_num : (1:ℝ) < 7/6)
  have h₀ : Summable (fun j : ℤ => if j = 0 then (1:ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by simp)
  refine (ha.add h₀).of_nonneg_of_le axialMajorant_nonneg ?_
  intro j
  by_cases hj : j = 0
  · subst j
    simp [axialMajorant]
  rw [axialMajorant, ite_eq_right hj, add_zero]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (by exact_mod_cast hj))
    (le_max_right _ _) (by norm_num)

theorem majorant_axis (k : Frequency) {j : ℤ} (h : |(j:ℝ)| ≤ height k) :
    (height k)^(-(7/6:ℝ)) ≤ axialMajorant j :=
  Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (le_max_left _ _))
    (max_le (height_ge _) h) (by norm_num)

theorem majorant_eq (k : Frequency) :
    majorant k = (height k)^(-(7/6:ℝ)) *
      ((height k)^(-(7/6:ℝ)) * (height k)^(-(7/6:ℝ))) := by
  rw [majorant, Real.sqrt_eq_rpow, ← Real.rpow_natCast (height k) 4,
    ← Real.rpow_sub (height_pos k), ← Real.rpow_add (height_pos k),
    ← Real.rpow_add (height_pos k)]
  norm_num

theorem summable_majorant : Summable majorant := by
  let e : Frequency ≃ ℤ × ℤ × ℤ := Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv ℤ)
  have hs := summable_axialMajorant
  have hn : 0 ≤ axialMajorant := axialMajorant_nonneg
  have hh := hs.mul_of_nonneg (hs.mul_of_nonneg hs hn hn) hn
    (fun _ => mul_nonneg (axialMajorant_nonneg _) (axialMajorant_nonneg _))
  refine (hh.comp_injective e.injective).of_nonneg_of_le majorant_nonneg ?_
  intro k
  rw [majorant_eq]
  have h₀ : 0 ≤ height k ^ (-(7/6:ℝ)) := (Real.rpow_pos_of_pos (height_pos k) _).le
  exact mul_le_mul (majorant_axis k (time_height k)) (mul_le_mul
    (majorant_axis k (space_height k 0)) (majorant_axis k (space_height k 1))
    h₀ (axialMajorant_nonneg _)) (mul_nonneg h₀ h₀) (axialMajorant_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
