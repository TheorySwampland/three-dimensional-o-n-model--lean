module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# A cubic remainder for the Newton kernel

Let a denote the distance to the evaluation point, b the distance
after displacement, and v the length of that displacement. Using
b−a in the reciprocal identity gives an exact third order remainder.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

variable {a b v q : ℝ}

theorem reciprocal (ha : 0 < a) (hb : 0 < b) (he : b^2 = v^2 - 2*q + a^2) :
    1/b - (1/a + q/a^3 + (3*q^2-v^2*a^2)/(2*a^5)) =
      3 * (v^2-(b-a)^2) * (a*(b-a)-q) / (4*a^5) - (b-a)^3 / (a^3*b) := by
  have hq : q = (v^2+a^2-b^2)/2 := by linarith
  rw [hq]
  field_simp
  ring

theorem remainder_le (ha : 0 < a) (hv : 0 ≤ v) (hs : v ≤ a/2)
    (he : b^2 = v^2 - 2*q + a^2) (hh : |b-a| ≤ v) (hq : |q| ≤ v*a) :
    |1/b - (1/a + q/a^3 + (3*q^2-v^2*a^2)/(2*a^5))| ≤ (4/a^4)*v^3 := by
  have hba : a/2 ≤ b := by linarith [(abs_le.mp hh).1]
  have hb := (half_pos ha).trans_le hba
  have h₁ : |v^2-(b-a)^2| ≤ v^2 := by
    have hsq : (b-a)^2 ≤ v^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [abs_of_nonneg (sub_nonneg.mpr hsq)]
    exact sub_le_self _ (sq_nonneg _)
  have h₂ : |a*(b-a)-q| ≤ 2*a*v := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos ha,abs_neg]
    linarith [mul_le_mul_of_nonneg_left hh ha.le]
  rw [reciprocal ha hb he,sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_div,abs_div,abs_mul,abs_mul,abs_pow,
    abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (show 0 < 4*a^5 by positivity),
    abs_of_pos (show 0 < a^3*b by positivity)]
  calc
    _ ≤ 3 * v^2 * (2*a*v) / (4*a^5) + v^3 / (a^3*(a/2)) := by gcongr
    _ = (7/2 / a^4)*v^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

def jet (x y : Space) : ℝ :=
  1/‖y‖ + ⟪x,y⟫_ℝ/‖y‖^3 + (3*⟪x,y⟫_ℝ^2-‖x‖^2*‖y‖^2)/(2*‖y‖^5)

theorem jet_bound {x y : Space} (hy : y ≠ 0) (hx : ‖x‖ ≤ ‖y‖/2) :
    |‖x-y‖⁻¹ - jet x y| ≤ (4/‖y‖^4)*‖x‖^3 := by
  have hv := abs_norm_sub_norm_le (x-y) (-y)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hv
  unfold jet
  rw [← one_div]
  exact remainder_le (norm_pos_iff.mpr hy) (norm_nonneg _) hx
    (norm_sub_sq_real _ _) hv (abs_real_inner_le_norm _ _)

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
