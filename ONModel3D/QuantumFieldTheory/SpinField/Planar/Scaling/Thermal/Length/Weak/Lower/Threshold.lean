module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower.Scale

/-! The sixth-power threshold compensates for the two sampling
densities. Its row budget leaves fewer than half the smaller window
exceptional, with the extra square of the radius ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical
open NonGaussian (betaChi)

namespace Lower

variable {β c d Z : ℝ} {s t : ℕ}

def allowance (c : ℝ) := min 1 c / (2 * 343^2)
def cutoff (c β : ℝ) (s t : ℕ) :=
  allowance c * ((t:ℝ) / s)^6 * level β s^2

theorem allowance_pos (hc : 0 < c) : 0 < allowance c := by
  unfold allowance
  positivity

theorem cutoff_pos (hc : 0 < c) (hb : β ∈ Set.Ioc 0 betaChi)
    (hs : 1 ≤ s) (ht : 1 ≤ t) : 0 < cutoff c β s t := by
  have ha := allowance_pos hc
  have hl := level_pos hb hs
  unfold cutoff
  positivity

theorem total (hc : 0 < c) (hs : 1 ≤ s) (β : ℝ) (t : ℕ) :
    cutoff c β s t * ((box (3*s)).card:ℝ)^2 ≤
      min 1 c / 2 * (t:ℝ)^6 * level β s ^ 2 := by
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hl : ((box (3*s)).card:ℝ) ≤ 343*(s:ℝ)^3 := by
    have h := StatisticalMechanics.Stiffness.Compact.box_card_le 3 hs
    norm_num at h
    exact h
  have ha := allowance_pos hc
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2)
    (show 0 ≤ cutoff c β s t by unfold cutoff; positivity)).trans_eq ?_
  unfold cutoff allowance
  field_simp

theorem for_square (hc : 0 < c) (hs : 1 ≤ s) (hd : (t:ℝ)^3 ≤ d) (β : ℝ) :
    cutoff c β s t * ((box (3*s)).card:ℝ)^2 ≤ d^2 * level β s ^ 2 := by
  refine (total hc hs β t).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hm : min 1 c / 2 ≤ 1 := by linarith only [min_le_left (1:ℝ) c]
  refine (mul_le_of_le_one_left (by positivity) hm).trans ?_
  rw [show (t:ℝ)^6 = ((t:ℝ)^3)^2 by ring]
  exact pow_le_pow_left₀ (by positivity) hd _

theorem for_count (hc : 0 < c) (hb : β ∈ Set.Ioc 0 betaChi)
    (hs : 1 ≤ s) (ht : t ≤ s) (hd : (t:ℝ)^3 ≤ d)
    (hz : Z * (c * X β s) ≤ cutoff c β s t * ((box (3*s)).card:ℝ)^2) :
    2 * Z * (s:ℝ)^2 ≤ d * (t:ℝ)^2 := by
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hx := positive hb s
  have h := (hz.trans (total hc hs β t)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_right (1:ℝ) c)
        zero_le_two) (show 0 ≤ (t:ℝ)^6 by positivity)) (sq_nonneg _))
  rw [level_sq hb] at h
  have h₁ : 2 * Z * (s:ℝ)^3 ≤ (t:ℝ)^6 := by
    apply le_of_mul_le_mul_right _ (show 0 < (c * X β s)/(2*(s:ℝ)^3) by positivity)
    exact le_trans (le_of_eq (by field_simp)) (le_trans h (le_of_eq (by field_simp)))
  apply le_of_mul_le_mul_right _ h₀
  calc
    _ = 2 * Z * (s:ℝ)^3 := by ring
    _ ≤ (t:ℝ)^6 := h₁
    _ = ((t:ℝ)^3 * (t:ℝ)^2) * t := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
      (Nat.cast_le.mpr ht) (Nat.cast_nonneg _) (mul_nonneg ((show 0 ≤ (t:ℝ)^3 by positivity).trans hd)
        (sq_nonneg _))

end Lower
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
