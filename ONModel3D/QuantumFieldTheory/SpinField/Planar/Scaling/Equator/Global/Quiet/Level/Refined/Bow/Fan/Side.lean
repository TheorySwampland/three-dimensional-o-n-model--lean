module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The oriented side of a diameter is a sign of the perpendicular
coordinate, independently of the displacement of the midpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Real Set Metric
open scoped ComplexConjugate

variable {α β γ b : ℝ} {x : ℂ}

theorem direction_positive (h : γ < α) (b : ℝ) :
    direction (γ • unit b) (α • unit b) = unit b := by
  rw [direction,← sub_smul,norm_smul,unit_norm,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr h.le),
    smul_smul,inv_mul_cancel₀ (sub_pos.mpr h).ne',one_smul]

theorem direction_negative (h : 0 < β + γ) (b : ℝ) :
    direction (γ • unit b) (-β • unit b) = -unit b := by
  rw [direction,← sub_smul,norm_smul,unit_norm,mul_one,show -β-γ = -(β+γ) by ring,
    norm_neg,Real.norm_of_nonneg h.le,neg_smul,smul_neg,smul_smul,
    inv_mul_cancel₀ h.ne',one_smul]

theorem on_side (x : ℂ) (b γ : ℝ) :
    direction (γ • unit b) x ∈ Edge.arc (unit b) (-unit b) ↔ 0 < across x b := by
  let a := ‖x - γ • unit b‖⁻¹
  have he :
      ((direction (γ • unit b) x-unit b)*conj (-unit b-unit b)).im =
        -(2*a*across x b) := by
    change ((a • (x-γ • unit b)-unit b)*conj (-unit b-unit b)).im = _
    simp only [unit,across,Complex.mul_im,Complex.conj_im,Complex.conj_re,Complex.sub_re,
      Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    ring
  rw [Edge.arc,mem_ofPred_eq,he,neg_lt_zero]
  constructor
  · exact fun h => pos_of_mul_pos_right h (show 0 ≤ 2*a by unfold a; positivity)
  intro hx
  have hn : x ≠ γ • unit b := by
    rintro rfl
    simp only [across,unit,Complex.smul_re,Complex.smul_im,smul_eq_mul] at hx
    linarith only [hx]
  exact mul_pos (mul_pos two_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))) hx

theorem line_side {p q : ℝ → ℝ} {r : ℝ} (hp : 0 < p r) (hq : 0 < q r) (b : ℝ) (x : ℂ) :
    x ∈ side ((line b p q).center r) ((line b p q).start r) ((line b p q).finish r) ↔
      0 < across x b := by
  simp only [side,line,mem_ofPred_eq]
  rw [direction_positive (by linarith only [hp,hq] : (p r-q r)/2 < p r),
    direction_negative (by linarith only [hp,hq] : 0 < q r + (p r-q r)/2),on_side]

theorem reflected (θ d r b v : ℝ) (x : ℂ) :
    score θ d r x (b+v) - score θ d r x (b-v) =
      4*offset θ d r * across x b * sin v := by
  simp only [score_eq,along,across,cos_add,cos_sub,sin_add,sin_sub]
  ring

theorem compare {θ d r v : ℝ} (h : Data θ d r) (hv : v ∈ Icc 0 π)
    (hp : x ∈ cap (θ,r) d (b+v)) (hn : x ∉ cap (θ,r) d (b-v)) :
    0 < across x b := by
  have ha : 0 < score θ d r x (b+v) := (h.mem _).mp hp
  have hb : score θ d r x (b-v) ≤ 0 := le_of_not_gt fun hh => hn ((h.mem _).mpr hh)
  have hi := sub_pos.mpr (hb.trans_lt ha)
  rw [reflected] at hi
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_left hi (sin_nonneg_of_nonneg_of_le_pi hv.1 hv.2))
    (mul_pos (by norm_num) h.offset_bounds.1).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
