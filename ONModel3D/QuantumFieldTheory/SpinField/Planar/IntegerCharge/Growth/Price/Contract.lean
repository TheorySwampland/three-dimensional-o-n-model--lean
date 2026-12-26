module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price.Envelope

/-! The envelope loses at most the square of the contraction.
At a maximizing radius this compares it directly with the original
profile. A power bound with a positive margin passes to the envelope
with the same constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price

variable {g : ℝ → ℝ} {r t η C : ℝ}

theorem Shape.factor16 (h : Shape g) (hr : 0 < r) :
    envelope g (r/16) ≤ 256 * envelope g r := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  linarith only [h.scale (by positivity : 0 < r/16) (by linarith only [hr] : r/16 ≤ r)]

theorem Shape.factor4 (h : Shape g) (hr : 0 < r) :
    envelope g (r/4) ≤ 16 * envelope g r := by
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp
  linarith only [h.scale (by positivity : 0 < r/4) (by linarith only [hr] : r/4 ≤ r)]

theorem Shape.record_le (h : Shape g) (hr : 0 < r) (he : envelope g (4*r) = g (4*r))
    (ht : 0 < t) (ht' : t ≤ 4*r) : envelope g r ≤ 16 * g t := by
  have hs := h.factor4 (show 0 < 4*r by positivity)
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0), he] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (h.anti ht ht') (by norm_num))

theorem Shape.price_le (h : Shape g) (hη : 0 < η) (hC : 0 < C)
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → t^(2-η) * g t ≤ C) (hr : 0 < r) (hr' : r ≤ 1) :
    r^(2-η) * envelope g r ≤ C := by
  obtain ⟨t, ht, htr, he⟩ := h.attain hr
  have hp (x : ℝ) (hx : 0 < x) (u : ℝ) : x^η * (x^(2-η) * u) = x^2 * u := by
    rw [← mul_assoc, ← Real.rpow_add hx, show η + (2-η) = 2 by ring, Real.rpow_two]
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr η)).mp
  rw [hp r hr, he, ← hp t ht]
  exact (mul_le_mul_of_nonneg_left (hb t ht (htr.trans hr'))
    (Real.rpow_pos_of_pos ht η).le).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le htr hη.le) hC.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Price
