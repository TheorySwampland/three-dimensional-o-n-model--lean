module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Trim
import Mathlib.Tactic.Linarith

/-! Differences of local truncations are bounded readings with a quadratic tail estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical MeasureTheory
open Margin.Sequence (Reading)
open Probe (trim)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian.Charge.Truncation (clip continuous_clip abs_clip clip_eq)

def clipDifference (c d x : ℝ) : ℝ := clip c x - clip d x

theorem continuous_clipDifference (c d : ℝ) : Continuous (clipDifference c d) :=
  (continuous_clip c).sub (continuous_clip d)

theorem abs_clipDifference_le {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (x : ℝ) :
    |clipDifference c d x| ≤ c + d :=
  (abs_sub _ _).trans (add_le_add (abs_clip hc x) (abs_clip hd x))

private theorem abs_clip_error_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    |clip c x - x| ≤ c⁻¹ * x^2 := by
  by_cases hx : |x| ≤ c
  · rw [clip_eq hx,sub_self,abs_zero]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (sq_nonneg _)
  have h : |clip c x - x| ≤ |x| := by
    by_cases h₀ : 0 ≤ x
    · have h₁ : 0 ≤ min c x := le_min hc.le h₀
      rw [clip,max_eq_right ((neg_nonpos.mpr hc.le).trans h₁),abs_of_nonneg h₀]
      exact abs_le.mpr ⟨by linarith only [h₁], sub_nonpos.mpr (min_le_right _ _) |>.trans h₀⟩
    · have h₁ := le_of_not_ge h₀
      rw [clip,min_eq_right (h₁.trans hc.le),abs_of_nonpos h₁]
      exact abs_le.mpr ⟨by linarith only [sub_nonneg.mpr (le_max_right (-c) x),h₁],
        by linarith only [max_le (neg_nonpos.mpr hc.le) h₁]⟩
  refine h.trans ?_
  rw [← div_eq_inv_mul,le_div_iff₀ hc,← sq_abs,pow_two]
  exact mul_le_mul_of_nonneg_left (le_of_not_ge hx) (abs_nonneg _)

theorem abs_clipDifference_le_sq {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x : ℝ) :
    |clipDifference c d x| ≤ (c⁻¹ + d⁻¹) * x^2 := by
  rw [clipDifference,← sub_sub_sub_cancel_right (clip c x) (clip d x) x,add_mul]
  exact (abs_sub _ _).trans (add_le_add (abs_clip_error_le hc x) (abs_clip_error_le hd x))

variable {X : Field 2 → ℝ} {c d : ℝ}

def trimDifference (Q : FieldLaw 2) (hX : Measurable[zeroRecord] X)
    (hc : 0 < c) (hd : 0 < d) : Reading Q zeroRecord where
  value := clipDifference c d ∘ X
  measurable := ((continuous_clipDifference c d).measurable.comp hX).aestronglyMeasurable
  bounded := ⟨c+d,.of_forall fun w => abs_clipDifference_le hc.le hd.le (X w)⟩

theorem trimDifference_value (Q : FieldLaw 2) (hX : Measurable[zeroRecord] X)
    (hc : 0 < c) (hd : 0 < d) (w : Field 2) :
    (trimDifference Q hX hc hd).value w = clipDifference c d (X w) := rfl

theorem trimDifference_multiplier (Q : FieldLaw 2) (hX : Measurable[zeroRecord] X)
    (hc : 0 < c) (hd : 0 < d) :
    (trimDifference Q hX hc hd).multiplier =
      (trim Q hX hc).multiplier - (trim Q hX hd).multiplier := by
  ext x : 1
  apply Subtype.ext
  change _ = ((trim Q hX hc).multiplier x).val - ((trim Q hX hd).multiplier x).val
  apply Lp.ext
  filter_upwards [(trimDifference Q hX hc hd).multiplier_apply x,
    (trim Q hX hc).multiplier_apply x,(trim Q hX hd).multiplier_apply x,
    Lp.coeFn_sub ((trim Q hX hc).multiplier x).val ((trim Q hX hd).multiplier x).val] with w h₁ h₂ h₃ h₄
  rw [h₁,h₄]
  change (↑(clip c (X w) - clip d (X w)) : ℂ) * x.val w =
    ((trim Q hX hc).multiplier x).val w - ((trim Q hX hd).multiplier x).val w
  rw [h₂,h₃,Complex.ofReal_sub,sub_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
