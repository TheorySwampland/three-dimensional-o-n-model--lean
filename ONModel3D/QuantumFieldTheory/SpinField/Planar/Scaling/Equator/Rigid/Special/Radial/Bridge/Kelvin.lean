module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cutoff
import Mathlib.Tactic.FieldSimp

/-! Inverting the plane turns the quadratic stress integral into a
translation integral. Both cutoffs are one wherever their jump is nonzero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter MeasureTheory

theorem kelvin_plate {f g : ℂ → ℂ} {r b q : ℝ} (hr : 0 < r) (hb : 0 < b) (hq : r ≤ q)
    (hf : ∀ y, 4*r ≤ ‖y‖ → f y = 0) (hg : ∀ y, 4*b ≤ ‖y‖ → g y = 0)
    (he : ∀ y ≠ 0, ((‖y‖^6 : ℝ) : ℂ) * f y = g ((‖y‖^2)⁻¹ • y)) :
    (∫ y, (plateAt q y * ‖y‖^2) • f y) = ∫ y, plateAt b y • g y := by
  have h₁ (y : ℂ) : (plateAt q y * ‖y‖^2) • f y = ‖y‖^2 • f y := by
    rcases le_total ‖y‖ (4*r) with h|h
    · rw [plateAt_one (hr.trans_le hq) (h.trans (by gcongr)),one_mul]
    · rw [hf y h,smul_zero,smul_zero]
  have h₂ (y : ℂ) : plateAt b y • g y = g y := by
    rcases le_total ‖y‖ (4*b) with h|h
    · rw [plateAt_one hb h,one_smul]
    · rw [hg y h,smul_zero]
  simp_rw [h₁,h₂]
  rw [kelvin_area g]
  refine integral_congr_ae ?_
  filter_upwards [volume.ae_ne (0:ℂ)] with y hy
  rw [← he y hy,← Complex.real_smul,smul_smul]
  have h₃ := norm_ne_zero_iff.mpr hy
  rw [show (‖y‖^4)⁻¹ * ‖y‖^6 = ‖y‖^2 by field_simp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
end
