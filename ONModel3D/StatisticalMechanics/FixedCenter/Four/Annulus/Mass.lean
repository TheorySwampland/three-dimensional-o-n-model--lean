module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Packing
import Mathlib.Tactic

/-! The shifted interval estimate yields a bound proportional to the
squared radius of the inner disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus

open MeasureTheory Finset Filter

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r F G : X → ℝ} {h A y a : ℝ}

namespace Input

variable (u : Input μ r F G h A)
include u

theorem packed (hy : 0 < y) (hY : y ≤ h^2) :
    (count h y : ℝ) * (∫ x in {x | r x ^ 2 ≤ y}, F x ∂μ) ≤ A * ∫ x, G x ∂μ := by
  have he (i : ℕ) (hi : i ∈ range (count h y)) :
      (∫ x in {x | r x ^ 2 ≤ y}, F x ∂μ) ≤ A * ∫ x in band r h y i, G x ∂μ :=
    u.shift y hy hY (offset h y i) (offset_mem hy hi).1 (offset_mem hy hi).2
  have hx := sum_le_sum he
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left
    (sum_band_le u.measurable u.second u.right h hy) u.nonneg)

theorem mass (hy : 0 < y) (hY : y ≤ h^2) :
    (∫ x in {x | r x ^ 2 ≤ y}, F x ∂μ) ≤ 4*A*y/h^2 * ∫ x, G x ∂μ := by
  have hf : 0 ≤ ∫ x in {x | r x ^ 2 ≤ y}, F x ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae u.left)
  have hg : 0 ≤ ∫ x, G x ∂μ := integral_nonneg_of_ae u.right
  have hh := u.pos
  have ha := u.nonneg
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (count_bound h hy) hf,
    mul_le_mul_of_nonneg_right (u.packed hy hY) hy.le,
    show 0 ≤ A * y * (∫ x, G x ∂μ) by positivity]

theorem disk (ha : 0 < a) (hah : a ≤ h) :
    (∫ x in {x | r x ≤ a}, F x ∂μ) ≤ 4*A*a^2/h^2 * ∫ x, G x ∂μ := by
  refine (setIntegral_mono_set u.first.integrableOn (ae_restrict_of_ae u.left) ?_).trans
    (u.mass (sq_pos_of_pos ha) (pow_le_pow_left₀ ha.le hah 2))
  filter_upwards [u.radius] with x hx
  exact fun hxa => pow_le_pow_left₀ hx hxa 2

end Input

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus
end
