module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Central

/-! The commutator with the doubling boost gives a single choice
of lifts respecting both addition and every positive rescaling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear

open scoped commutatorElement

variable {G : Type*} [Group G] {B P : ℝ → G}
    (hadd : ∀ b c, Central B P ((P (b+c))⁻¹ * (P b * P c)))
    (hscale : ∀ r > 0, ∀ b, Central B P ((P (r*b))⁻¹ * (B r * P b * (B r)⁻¹)))

include hadd hscale in
theorem corrected_add (b c : ℝ) :
    ⁅B 2,P (b+c)⁆ = ⁅B 2,P b⁆ * ⁅B 2,P c⁆ := by
  have hc := shear_commute hadd hscale
  have he : Commute (B 2 * P c * (B 2)⁻¹) (P b) := by
    simpa only [mul_inv_cancel_left] using
      (hc (2*c) b).mul_left ((hscale 2 zero_lt_two c).shear b)
  have hh : Commute (P b) ⁅B 2,P c⁆ := (he.mul_left (hc c b).inv_left).symm
  rw [← same_right ((hadd b c).boost 2 zero_lt_two),
    commutatorElement_mul_right_eq_mul_conj,hh.right_comm,mul_inv_cancel_right]

include hscale in
theorem corrected_scale {r : ℝ} (hr : 0 < r) (hb : Commute (B r) (B 2)) (b : ℝ) :
    B r * ⁅B 2,P b⁆ = ⁅B 2,P (r*b)⁆ * B r := by
  rw [← mul_inv_eq_iff_eq_mul,conjugate_commutatorElement,hb.eq,mul_inv_cancel_right,
    same_right ((hscale r hr b).boost 2 zero_lt_two)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear
