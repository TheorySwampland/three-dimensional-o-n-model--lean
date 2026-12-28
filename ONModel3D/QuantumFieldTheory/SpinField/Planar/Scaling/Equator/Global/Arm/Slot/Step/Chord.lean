module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Arc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Circular height and its derivative on a short margin

The derivative is bounded by one and has Lipschitz constant
4/r throughout the first half-radius. The quadratic height error is
kept separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {s t : ℝ}

def slope (r s : ℝ) := -s / chord r s

theorem radicand (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) : 0 < r^2 - s^2 := by
  nlinarith only [sq_pos_of_pos hr,pow_le_pow_left₀ hs.1 hs.2 2]

theorem chord_lower (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) : r/2 ≤ chord r s := by
  apply Real.le_sqrt_of_sq_le
  nlinarith only [sq_pos_of_pos hr,pow_le_pow_left₀ hs.1 hs.2 2]

theorem chord_square (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) :
    (chord r s)^2 = r^2 - s^2 :=
  Real.sq_sqrt (radicand hr hs).le

theorem chord_error (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) :
    |chord r s - r| * r ≤ s^2 := by
  have h₁ := (half_pos hr).trans_le (chord_lower hr hs)
  have h₂ := chord_le (show |s| < r by
    rw [abs_of_nonneg hs.1]
    exact hs.2.trans_lt (half_lt_self hr))
  rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
  linarith only [chord_square hr hs,mul_nonneg h₁.le (sub_nonneg.mpr h₂)]

theorem slope_at (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) :
    HasDerivAt (chord r) (slope r s) s := by
  have h : HasDerivAt (fun x : ℝ => r^2-x^2) (-(2*s)) s := by
    simpa using (((hasDerivAt_id' s).pow 2).const_sub (r^2))
  convert h.sqrt (radicand hr hs).ne' using 1
  · rfl
  unfold slope chord
  ring

theorem slope_mul (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) :
    slope r s * chord r s = -s :=
  div_mul_cancel₀ _ ((half_pos hr).trans_le (chord_lower hr hs)).ne'

theorem slope_le (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) : |slope r s| ≤ 1 := by
  have hc := (half_pos hr).trans_le (chord_lower hr hs)
  rw [slope,abs_div,abs_neg,abs_of_nonneg hs.1,abs_of_pos hc,div_le_iff₀ hc,one_mul]
  exact hs.2.trans (chord_lower hr hs)

theorem chord_lip (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) (ht : t ∈ Icc 0 (r/2)) :
    |chord r s - chord r t| ≤ |s-t| := by
  have hc : r ≤ chord r s + chord r t := by
    linarith only [chord_lower hr hs,chord_lower hr ht]
  have he : (chord r s - chord r t) * (chord r s + chord r t) = -(s-t)*(s+t) := by
    linarith only [chord_square hr hs,chord_square hr ht]
  apply le_of_mul_le_mul_right _ (hr.trans_le hc)
  rw [← abs_of_pos (hr.trans_le hc),←abs_mul,he,abs_mul,abs_neg,
    abs_of_nonneg (add_nonneg hs.1 ht.1),abs_of_pos (hr.trans_le hc)]
  exact mul_le_mul_of_nonneg_left (by linarith only [hs.2,ht.2,hc]) (abs_nonneg _)

theorem slope_lip (hr : 0 < r) (hs : s ∈ Icc 0 (r/2)) (ht : t ∈ Icc 0 (r/2)) :
    |slope r s - slope r t| * r ≤ 4*|s-t| := by
  have hc := (half_pos hr).trans_le (chord_lower hr hs)
  have he : (slope r s - slope r t) * chord r s =
      -(s-t) + slope r t * (chord r t - chord r s) := by
    linarith only [slope_mul hr hs,slope_mul hr ht]
  have he' : |slope r s - slope r t| * chord r s ≤ |s-t| + |s-t| := by
    rw [←abs_of_pos hc,←abs_mul,he]
    refine (abs_add_le _ _).trans (add_le_add (abs_neg _).le ?_)
    rw [abs_mul,abs_sub_comm (chord r t)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (slope_le hr ht)).trans (chord_lip hr hs ht)
  linarith only [he',mul_le_mul_of_nonneg_left (chord_lower hr hs)
    (abs_nonneg (slope r s - slope r t))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
