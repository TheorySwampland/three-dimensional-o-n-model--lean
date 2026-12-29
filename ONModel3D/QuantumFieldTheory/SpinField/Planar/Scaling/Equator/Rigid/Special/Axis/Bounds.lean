module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Slope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Growth
import Mathlib.Tactic.FieldSimp

/-! The one-sided majorant already places the supporting power strictly
inside the magnetic exponent interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter

theorem bounds {G : ℝ → ℝ} {η q : ℝ} (h : Thermal.Reheat.Strict G η)
    (he : ∀ x : ℝ, 0 < x → G x ≤ G 1 * x ^ (-q)) :
    1 + η ≤ q ∧ q ≤ 3/2 - η := by
  obtain ⟨c,C,hc,_,hh⟩ := h.ratio
  have hb : ∀ᶠ j : ℕ in atTop, c * (j:ℝ) ^ (1 + η) ≤ (j:ℝ) ^ q ∧
      (j:ℝ) ^ q ≤ C * (j:ℝ) ^ (3/2 - η) := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
    have hu : 1 ≤ (j:ℝ) := Nat.one_le_cast.mpr hj
    have hlo := (hh (j:ℝ)⁻¹ 1 (inv_pos.mpr hj') (inv_le_one_of_one_le₀ hu)).1
    have hhi := (hh 1 j one_pos hu).2
    rw [one_div,inv_inv] at hlo
    rw [div_one] at hhi
    constructor
    · refine hlo.trans ((div_le_iff₀ (h.positive _ one_pos)).mpr ?_)
      simpa only [Real.inv_rpow hj'.le,← Real.rpow_neg hj'.le,neg_neg,mul_comm (G 1)] using
        he _ (inv_pos.mpr hj')
    refine le_trans ((le_div_iff₀ (h.positive _ hj')).mpr ?_) hhi
    refine (mul_le_mul_of_nonneg_left (he _ hj') (Real.rpow_pos_of_pos hj' q).le).trans_eq ?_
    rw [Real.rpow_neg hj'.le]
    field_simp
  constructor
  · exact le_of_not_gt fun hq => Thermal.incompatible_powers
      (cov := fun j => (j:ℝ)^q) tendsto_natCast_atTop_atTop hq hc
      (C := 1) (hb.frequently.mono fun _ hj => ⟨hj.1,(one_mul _).ge⟩)
  exact le_of_not_gt fun hq => Thermal.incompatible_powers
    (cov := fun j => (j:ℝ)^q) tendsto_natCast_atTop_atTop hq one_pos
    (C := C) (hb.frequently.mono fun _ hj => ⟨(one_mul _).le,hj.2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
