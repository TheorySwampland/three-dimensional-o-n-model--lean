module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Definition
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Comparison of the heated dipole covariance estimates in
`xy-cft/uniqueness.md` (4)–(5). The inner radius and the initial outer
radius are fixed before taking the limit in the dyadic index. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter

/-- On scales going to infinity an upper estimate with a smaller exponent
is incompatible with a positive lower estimate, even along a subsequence. -/
theorem incompatible_powers {S cov : ℕ → ℝ} {a b c C : ℝ}
    (hS : Tendsto S atTop atTop) (hgap : b < a) (hc : 0 < c)
    (h : ∃ᶠ j in atTop, c * S j ^ a ≤ cov j ∧ cov j ≤ C * S j ^ b) : False := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hgap)).comp hS
  obtain ⟨j, ⟨hl, hu⟩, hs, hlarge⟩ := (h.and_eventually
    ((hS.eventually_gt_atTop 0).and (ht.eventually_gt_atTop (C / c)))).exists
  change C / c < S j ^ (a - b) at hlarge
  rw [Real.rpow_sub hs, div_lt_iff₀' hc, ← mul_div_assoc,
    lt_div_iff₀ (Real.rpow_pos_of_pos hs _)] at hlarge
  exact hlarge.not_ge (hl.trans hu)

/-- The gap between the heat and infrared exponents is `1 / 8`. -/
theorem incompatible_dyadic {cov : ℕ → ℝ} {R c C : ℝ} (hR : 0 < R) (hc : 0 < c)
    (h : ∀ᶠ j : ℕ in atTop,
      c * (2 ^ j * R) ^ (-(45 : ℝ) / 16) ≤ cov j ∧
      cov j ≤ C * (2 ^ j * R) ^ (-(47 : ℝ) / 16)) : False := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).atTop_mul_const hR
  exact incompatible_powers (cov := cov) ht
    (by norm_num : -(47 : ℝ) / 16 < -(45 : ℝ) / 16) hc h.frequently

/-- The heat estimate can be restricted to any fixed dyadic progression. -/
def DyadicUpper (cov : ℝ → ℝ → ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∀ R > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    cov r (2 ^ j * R) ≤ C * (2 ^ j * R) ^ (-(47 : ℝ) / 16)

/-- The infrared estimate may choose the starting scale after the inner
radius has been fixed. -/
def DyadicLower (cov : ℝ → ℝ → ℝ) : Prop :=
  ∀ᶠ r : ℝ in atTop, ∃ R > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ j : ℕ in atTop,
    c * (2 ^ j * R) ^ (-(45 : ℝ) / 16) ≤ cov r (2 ^ j * R)

/-- Both estimates are read on the same heated field and the same pair
of dipoles. The upper constant may depend on both radii. -/
theorem DyadicLower.not_upper {cov : ℝ → ℝ → ℝ} (hl : DyadicLower cov) :
    ¬ DyadicUpper cov := by
  intro hu
  obtain ⟨r, hr, R, hR, c, hc, hlo⟩ := ((eventually_gt_atTop 0).and hl).exists
  obtain ⟨C, _, hup⟩ := hu r hr R hR
  exact incompatible_dyadic (cov := fun j => cov r (2 ^ j * R)) hR hc (hlo.and hup)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
