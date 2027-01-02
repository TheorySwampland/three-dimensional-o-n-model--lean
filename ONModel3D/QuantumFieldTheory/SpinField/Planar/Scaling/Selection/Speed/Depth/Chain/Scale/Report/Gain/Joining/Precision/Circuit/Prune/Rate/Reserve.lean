module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Rate.Probability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A prescribed geometric coefficient still permits the quadratic contraction in the annular scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Real

variable {t α : ℝ}

def strength (α : ℝ) := 4 * (4 / α + 2) + 1

def reserve (t α : ℝ) := t^(-(4 / α + 2))

theorem strength_large (hα : 0 < α) (hα' : α ≤ 1) : 24 ≤ strength α := by
  have hh : 4 ≤ 4/α := (le_div_iff₀ hα).mpr (by linarith only [hα'])
  unfold strength
  linarith only [hh]

theorem reserve_spec (ht : 100 ≤ t) (hα : 0 < α) :
    0 < reserve t α ∧ reserve t α ≤ 1 ∧ 3*t^(-strength α) ≤ (reserve t α)^4 ∧
      (t*(2*reserve t α))^α ≤ t*(2*(t^4)⁻¹) := by
  have ht₀ : 0 < t := by linarith only [ht]
  have ht₁ : 1 ≤ t := by linarith only [ht]
  have ht₂ : 2 ≤ t := by linarith only [ht]
  have hv : 0 < reserve t α := rpow_pos_of_pos ht₀ _
  refine ⟨hv,?_,?_,?_⟩
  · exact rpow_le_one_of_one_le_of_nonpos ht₁ (neg_nonpos.mpr (by positivity))
  · refine (mul_le_mul_of_nonneg_right (show (3:ℝ) ≤ t by linarith only [ht])
        (rpow_pos_of_pos ht₀ _).le).trans_eq ?_
    unfold reserve strength
    rw [← rpow_mul_natCast ht₀.le]
    calc
      _ = t^(1:ℝ) * t^(-(4*(4/α+2)+1)) := by rw [rpow_one]
      _ = _ := by rw [← rpow_add ht₀]; congr 1; norm_num; ring
  have hs : t*(2*reserve t α) ≤ t^(-(4/α)) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht₂ hv.le) ht₀.le).trans_eq ?_
    calc
      _ = t^(1:ℝ) * (t^(1:ℝ) * t^(-(4/α+2))) := by rw [rpow_one]; rfl
      _ = _ := by rw [← rpow_add ht₀,← rpow_add ht₀]; congr 1; ring
  refine (rpow_le_rpow (mul_nonneg ht₀.le (mul_nonneg zero_le_two hv.le)) hs hα.le).trans ?_
  rw [← rpow_mul ht₀.le,show -(4/α)*α = -(4:ℝ) by field_simp,
    rpow_neg ht₀.le,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast]
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ (t^4)⁻¹) one_le_two).trans
    (le_mul_of_one_le_left (by positivity) ht₁)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
