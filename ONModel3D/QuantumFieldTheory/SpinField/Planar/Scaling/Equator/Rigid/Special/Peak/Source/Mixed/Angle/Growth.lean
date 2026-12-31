module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Ray
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The loss in the strip estimate is quadratic in the radius
near a tangency. On the real radius it is only linear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f : ℂ → ℂ} {t : ℂ} {C : ℝ}

theorem clearance (ht : 0 ≤ t.re) (hu : ‖t‖ ≤ 1) :
    1 - |(ratio t).im| = (2*(‖t‖^2 + t.re))/normSq (1+t) := by
  have ha := normSq_pos.mpr (add_ne ht)
  have hb : 0 ≤ 1-normSq t := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg t]
  rw [ratio_im,abs_div,abs_of_pos ha,abs_of_nonneg hb,Complex.sq_norm]
  field_simp
  rw [plus_sq]
  ring

theorem radial_weight (ht : 0 ≤ t.re) :
    ‖1 + (ratio t)^2‖ = 4*‖t‖/normSq (1+t) := by
  rw [ratio_weight (add_ne ht),norm_div,norm_mul,norm_pow,Complex.sq_norm]
  norm_num

theorem plus_bound (hu : ‖t‖ ≤ 1) : normSq (1+t) ≤ 4 := by
  have ht := (norm_add_le (1:ℂ) t).trans (add_le_add (show ‖(1:ℂ)‖ ≤ 1 from norm_one.le) hu)
  rw [normSq_eq_norm_sq]
  nlinarith [norm_nonneg (1+t)]

theorem estimate (hc : 0 < C)
    (h : ∀ z : ℂ, |z.im| < 1 → ‖f z‖ ≤ C / (1 - |z.im|)^6)
    (ht : 0 ≤ t.re) (hn : t ≠ 0) (hu : ‖t‖ ≤ 1) :
    ‖angular f t‖ * (‖t‖^2 + t.re)^6 ≤ C*4^3*‖t‖^3 := by
  have h₁ := normSq_pos.mpr (add_ne ht)
  have h₂ := norm_pos_iff.mpr hn
  have h₃ : 0 < ‖t‖^2+t.re := by positivity
  have hx := h _ (ratio_mem ht hn)
  rw [clearance ht hu] at hx
  rw [on_right f ht,right,normal,norm_mul,norm_pow,radial_weight ht]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ (4*‖t‖/normSq (1+t))^3)) (by positivity)).trans ?_
  calc
    _ = C * normSq (1+t)^3 * ‖t‖^3 := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (normSq_nonneg _) (plus_bound hu) _) hc.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
