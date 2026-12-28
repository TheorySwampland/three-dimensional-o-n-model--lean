module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Iteration

/-! Ir4 (2) in `xy-cft/infrared/line.md`. The start of the dyadic chain is
chosen once. The estimate then holds for every larger dyadic magnification
of the *same* inner dipole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter

variable {α ζ : ℝ} {d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ}

/-- Both inequalities of Ir4 (2), retaining the product of the local
spectral factors in the intermediate expression. -/
theorem Line.chain (h : Line α d m C) (hζ : 0 < ζ) :
    ∃ c > (0 : ℝ), ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ r : ℝ in atTop, ∀ j : ℕ,
      c * ((2 : ℝ)^(k+j))^(-(11:ℝ)/4 - ζ) ≤
        c * (weight d r (k+j))⁻¹ * ((2 : ℝ)^j)^(-ζ) ∧
      c * (weight d r (k+j))⁻¹ * ((2 : ℝ)^j)^(-ζ) ≤ C r (2^j * (2^k * r)) := by
  obtain ⟨c, hc, k, hk, hl⟩ := h.weighted hζ
  refine ⟨c, hc, k, hk, ?_⟩
  filter_upwards [hl, eventually_ge_atTop (1 : ℝ)] with r hr hr₁ j
  have hw := weight_pos d r (k+j)
  constructor
  · rw [neg_div, sub_eq_add_neg, Real.rpow_add (by positivity),
      Real.rpow_neg (by positivity) (11/4 : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (inv_anti₀ hw (weight_le h.spectrum hr₁ _))
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (pow_le_pow_right₀ one_le_two (Nat.le_add_left j k)) (neg_nonpos.mpr hζ.le))
      (by positivity) (by positivity)) hc.le
  · have hj := hr j
    rw [pair, Nat.add_comm k j, pow_add, mul_assoc, Nat.add_comm j k] at hj
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_iff₀' hw]
    exact hj

/-- At loss `1/16` one constant works for all sufficiently large fixed
inner radii, even in the unweighted physical units. -/
theorem Line.lower (h : Line α d m C) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ r : ℝ in atTop, ∃ c > (0 : ℝ), ∀ j : ℕ,
      c * ((2 : ℝ)^j * (2^k * r))^(-(45:ℝ)/16) ≤ C r (2^j * (2^k * r)) := by
  obtain ⟨c, hc, k, hk, hl⟩ := h.chain (show (0 : ℝ) < 1/16 by norm_num)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hl, eventually_ge_atTop (1 : ℝ)] with r hr hr₁
  refine ⟨c, hc, fun j => le_trans ?_ ((hr j).1.trans (hr j).2)⟩
  rw [show -(11 : ℝ)/4 - 1/16 = -45/16 by norm_num]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
  rw [Nat.add_comm, pow_add, ← mul_assoc]
  exact le_mul_of_one_le_right (by positivity) hr₁

/-- Version used for the contradiction with the fixed-inner-radius
thermal response bound. -/
theorem Line.eventually_lower (h : Line α d m C) :
    ∀ᶠ r : ℝ in atTop, ∃ R > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
      c * ((2 : ℝ)^j * R)^(-(45:ℝ)/16) ≤ C r (2^j * R) := by
  obtain ⟨k, _, hl⟩ := h.lower
  filter_upwards [hl, eventually_gt_atTop (0 : ℝ)] with r hr hr₀
  obtain ⟨c, hc, hj⟩ := hr
  exact ⟨2^k * r, by positivity, c, hc, Eventually.of_forall hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
