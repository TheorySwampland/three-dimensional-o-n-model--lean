module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Quantitative separation of distinct circular cuts in a
generation, including the case of the half-turn. The angular
index need not be even. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle

open Real Set Metric
open Twist.Fan (point angle)

variable {a b w : ℝ} {k n j : ℕ}

theorem chord (a b : ℝ) :
    dist (point a) (point b) = 2 * |sin ((a-b)/2)| := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity),dist_eq_norm,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Fan.real,Fan.real,Fan.imag,Fan.imag,
    mul_pow,sq_abs]
  have hc := cos_two_mul ((a-b)/2)
  rw [mul_div_cancel₀ _ two_ne_zero,cos_sub] at hc
  linarith only [hc,sin_sq_add_cos_sq a,sin_sq_add_cos_sq b,sin_sq_add_cos_sq ((a-b)/2)]

theorem lower (h : |a-b| ≤ π) : |a-b|/2 ≤ dist (point a) (point b) := by
  have hs := mul_le_sin (by positivity : 0 ≤ |a-b|/2) (by linarith only [h])
  have hh : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith only [pi_lt_four])
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ |a-b|/2 by positivity)
  have ha : sin (|a-b|/2) ≤ |sin ((a-b)/2)| := by
    rcases le_total 0 (a-b) with hv|hv
    · rw [abs_of_nonneg hv]
      exact le_abs_self _
    rw [abs_of_nonpos hv,neg_div,sin_neg]
    exact neg_le_abs _
  rw [chord]
  linarith only [hs,he,ha]

def direction (a : ℝ) := -(point a * Complex.I)

theorem directions (a b : ℝ) :
    dist (direction a) (direction b) = dist (point a) (point b) := by
  rw [direction,direction,dist_neg_neg,dist_eq_norm,← sub_mul,norm_mul,Complex.norm_I,
    mul_one,dist_eq_norm]

theorem opposite : direction π = Complex.I := by
  have ht : point π = -1 :=
    Complex.ext (by rw [Fan.real]; simp) (by rw [Fan.imag]; simp)
  simp [direction,ht]

theorem middle (hk : 0 < k) (hj : j ≤ count k n) :
    direction (angle k n j) = Complex.I ∨
      Fan.width k n / 4 ≤ dist (direction (angle k n j)) Complex.I := by
  have hw := Fan.positive hk n
  have hl := Fan.last hk n
  have hv : 0 ≤ angle k n j := by unfold angle; positivity
  have he : angle k n j ≤ 2*π :=
    (show angle k n j ≤ angle k n (count k n) from
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hw.le).trans_eq hl
  by_cases hc : 2*j = count k n
  · left
    rw [← hc,Fan.angle,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at hl
    rw [show angle k n j = π from mul_left_cancel₀ two_ne_zero hl,opposite]
  right
  rw [← opposite,directions]
  apply le_trans _ (lower (by rw [abs_le]; constructor <;> linarith only [hv,he]))
  unfold Fan.angle at hl ⊢
  rcases lt_or_gt_of_ne hc with h|h
  · have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt h)) hw.le
    push_cast at ht
    linarith only [hl,ht,neg_le_abs ((j:ℝ) * Fan.width k n - π)]
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt h)) hw.le
  push_cast at ht
  linarith only [hl,ht,le_abs_self ((j:ℝ) * Fan.width k n - π)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Circle
end
