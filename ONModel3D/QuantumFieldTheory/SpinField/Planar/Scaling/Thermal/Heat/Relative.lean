module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition

/-! The outer denominator of the dipole test. Only the cross-multiplied
growth bound in (3) of `xy-cft/uniqueness.md` and a positive short-distance
value are used, with no statement about other heated limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

/-- A coarse two-sided comparison sufficient for the heat argument. -/
structure Relative (G : ℝ → ℝ) : Prop where
  positive : ∀ x, 0 < x → 0 < G x
  ratio : ∃ C ≥ (1 : ℝ), ∀ x y, 0 < x → x ≤ y →
    G y ≤ C * G x ∧ G x ≤ C * (y/x)^2 * G y

namespace Relative

variable {G : ℝ → ℝ}

/-- The upper cross-product propagates positivity from arbitrarily
small nonzero separations, so no ratio is taken at a possible zero. -/
theorem of_growth {η c C : ℝ} (hη : 0 ≤ η) (hc : 0 < c) (hC : 0 < C)
    (hsmall : ∀ y : ℝ, 0 < y → ∃ x : ℝ, 0 < x ∧ x ≤ y ∧ 0 < G x)
    (hg : ∀ x y : ℝ, 0 < x → x ≤ y →
      c * (y/x) ^ (1+η) * G y ≤ G x ∧ G x ≤ C * (y/x) ^ (3/2-η) * G y) :
    Relative G := by
  have hp (y : ℝ) (hy : 0 < y) : 0 < G y := by
    obtain ⟨x, hx, hxy, h⟩ := hsmall y hy
    exact pos_of_mul_pos_right (h.trans_le (hg x y hx hxy).2) (by positivity)
  refine ⟨hp, max 1 (max c⁻¹ C), le_max_left _ _, ?_⟩
  intro x y hx hxy
  have hGy := hp y (hx.trans_le hxy)
  have hGx := hp x hx
  have hr : 1 ≤ y/x := (one_le_div hx).mpr hxy
  obtain ⟨hl, hu⟩ := hg x y hx hxy
  constructor
  · have ht := Real.one_le_rpow hr (show 0 ≤ 1 + η by linarith)
    refine le_trans (b := c⁻¹ * G x) ?_
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hGx.le)
    rw [← div_eq_inv_mul, le_div_iff₀' hc]
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le ht) hGy.le).trans hl
  · have hd : (y/x) ^ (3/2-η) ≤ (y/x) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    exact hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul
      ((le_max_right _ _).trans (le_max_right _ _)) hd (by positivity)
      (zero_le_one.trans (le_max_left _ _))) hGy.le)

/-- Uniform comparison for every shape with outer separation at least `a`. -/
theorem compare (h : Relative G) {a : ℝ} (ha : 0 < a) :
    ∃ K > (0 : ℝ), ∀ S d : ℝ, 0 < S → a ≤ d → G (S*d) ≤ K * G S := by
  obtain ⟨C, hC, hc⟩ := h.ratio
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨max C (C * (a⁻¹)^2), hC₀.trans_le (le_max_left _ _), ?_⟩
  intro S d hS hd
  have hp := ha.trans_le hd
  have hg := h.positive S hS
  rcases le_total 1 d with h₁ | h₁
  · exact (hc S (S*d) hS (le_mul_of_one_le_right hS.le h₁)).1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hg.le)
  · have hm := (hc (S*d) S (mul_pos hS hp) (mul_le_of_le_one_right hS.le h₁)).2
    rw [show S / (S*d) = d⁻¹ by field_simp] at hm
    refine hm.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right ?_) hg.le)
    gcongr

/-- Polynomial lower bound for the unnormalized outer expectation on a
fixed bounded set of shapes. The coefficient is independent of the shape. -/
theorem denominator (h : Relative G) {b : ℝ} (hb : 0 < b) :
    ∃ c > (0 : ℝ), ∀ S d : ℝ, 1 ≤ S → 0 < d → d ≤ b →
      c * S ^ (-(2 : ℝ)) ≤ G (S*d) := by
  obtain ⟨C, hC, hc⟩ := h.ratio
  obtain ⟨K, hK, hk⟩ := h.compare (inv_pos.mpr hb)
  have hC₀ := zero_lt_one.trans_le hC
  have hg := h.positive 1 zero_lt_one
  refine ⟨G 1 / (C*K), by positivity, ?_⟩
  intro S d hS hd hdb
  have hp := zero_lt_one.trans_le hS
  have hu := hk (S*d) d⁻¹ (mul_pos hp hd) (by simpa only [one_div] using one_div_le_one_div_of_le hd hdb)
  rw [mul_inv_cancel_right₀ hd.ne'] at hu
  have hl := (hc 1 S zero_lt_one hS).2
  rw [div_one] at hl
  rw [Real.rpow_neg hp.le, Real.rpow_two, ← div_eq_mul_inv, div_le_iff₀ (sq_pos_of_pos hp),
    div_le_iff₀ (mul_pos hC₀ hK)]
  exact hl.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring))

end Relative

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
