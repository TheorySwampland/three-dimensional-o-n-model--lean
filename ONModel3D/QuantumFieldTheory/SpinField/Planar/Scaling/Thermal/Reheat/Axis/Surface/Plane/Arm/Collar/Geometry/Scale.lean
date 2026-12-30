module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import Mathlib.Tactic.Positivity

/-! Every fixed multiple of the screening radius is eventually small
in mass units along the thermal rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained

open Critical Filter
open scoped Topology

variable {S : LatticeFamily} {β : ℕ → Length.Band} {a z : ℕ → Spacing} {μ : FieldLaw 2}
    (h : Reheat.Realization S β a z μ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

include h he in
theorem radius_mass (C : ℕ) {J : ℕ} (hJ : 0 < J) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ((C * ⌊Real.exp (t i) / (J:ℝ)⌋₊ : ℕ) : ℝ) * Thermal.m (β i) ≤ δ := by
  have hm := h.mass.const_mul (C:ℝ)
  rw [mul_zero] at hm
  filter_upwards [hm.eventually_le_const hδ] with i hi
  rw [he,inv_inv,← mul_assoc] at hi
  rw [Nat.cast_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    (m_nonneg (Length.in_band (β i).property))) hi
  exact (Nat.floor_le (by positivity)).trans (div_le_self (Real.exp_pos _).le (Nat.one_le_cast.mpr hJ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Retained
end
