module

public import ONModel3D.StatisticalMechanics.Cylinder.Frequency.Definition
import Mathlib.Tactic

/-! Restrict the field window before losing the two powers of t.
The same power of the width separates the two frequency ranges and
measures the final error. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate

open Filter
open Excess (lower upper)
open Shape (widths width_pos)

variable {L : ℕ+} {δ d t : ℝ}

theorem restrict (hd : δ < d) :
    ∀ᶠ L in widths, Set.Icc (lower δ L) (2 * upper δ L) ⊆ Set.Icc (lower d L) (upper d L) := by
  filter_upwards [(Excess.upper_far (sub_pos.mpr hd)).eventually_ge_atTop 2] with L hL
  refine Set.Icc_subset_Icc
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast L.pos) (neg_le_neg hd.le)) ?_
  refine (mul_le_mul_of_nonneg_right hL (Excess.upper_pos δ L).le).trans_eq ?_
  rw [upper,upper,upper,← Real.rpow_add (width_pos L),sub_add_cancel]

theorem height_scale (hd : 0 < d) (hs : d < 1/1000) (hδ : δ < d/256) (L : ℕ+) :
    1 ≤ (L.val:ℝ)^(d/16) ∧ upper δ L ≤ (L.val:ℝ)^(d/16) ∧
      (L.val:ℝ)^(d/16) ≤ Real.sqrt L.val ∧
      ((L.val:ℝ)^(d/16))^8 * (L.val:ℝ)^(-d/2) = 1 := by
  have h₁ : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  refine ⟨Real.one_le_rpow h₁ (by positivity),
    Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hd,hδ]),?_,?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hs])
  rw [← Real.rpow_mul_natCast (width_pos L).le,← Real.rpow_add (width_pos L),
    show d/16 * ((8:ℕ):ℝ) + -d/2 = 0 by norm_num; ring,Real.rpow_zero]

theorem below {x H z A e : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ x*t)
    (hH : 0 ≤ H) (hh : H ≤ x) (hA : 0 ≤ A) (hz : 0 ≤ z)
    (he : x^8*z = 1) (h : |t^2 * e| ≤ A * H^4 * z) :
    |e| ≤ A / x := by
  have hp := zero_lt_one.trans_le hx
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at h
  rw [le_div_iff₀' hp]
  calc
    _ ≤ x^3 * (t^2 * |e|) := by
      have hv := le_mul_of_one_le_left (mul_nonneg hp.le (abs_nonneg e))
        (one_le_pow₀ (n := 2) ht)
      exact hv.trans_eq (by ring)
    _ ≤ x^3 * (A * x^4 * z) := mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hH hh 4) hA) hz)) (by positivity)
    _ = A * x^7 * z := by ring
    _ ≤ A * x^8 * z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hA) hz
    _ = A := by rw [mul_assoc,he,mul_one]

theorem above {x H u A : ℝ} (hx : 0 < x) (hu : u ≤ x) (hh : x ≤ H) (hA : 0 ≤ A) :
    A * u / H^2 ≤ A / x := by
  rw [div_le_div_iff₀ (pow_pos (hx.trans_le hh) _) hx, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hu hx.le).trans
    (by rw [← sq]; exact pow_le_pow_left₀ hx.le hh _)) hA

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Propagate
