module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Definition

/-! Scaling of the bare two-point power at positive radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

theorem factor_pos (Δ : ℝ) {r : ℝ} (hr : 0 < r) : 0 < factor Δ r :=
  Real.rpow_pos_of_pos hr _

theorem factor_mul (Δ : ℝ) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    factor Δ (r * t) = factor Δ r * factor Δ t :=
  Real.mul_rpow hr.le ht.le

theorem factor_antitone {Δ : ℝ} (hΔ : 0 < Δ) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) :
    factor Δ t ≤ factor Δ r :=
  Real.rpow_le_rpow_of_nonpos hr hrt (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hΔ.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
