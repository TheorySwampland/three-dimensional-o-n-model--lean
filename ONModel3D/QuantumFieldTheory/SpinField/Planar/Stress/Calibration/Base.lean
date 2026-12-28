module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection

/-!
# Changing the two reference stencils on a fixed spin law

The measured factors are read from actual antipodal pairs. The ratio of any
two factors of one cubic type has a positive limit. The same transition
coefficient acts on every admissible probe, even if its own coefficient
vanishes. These assertions use calibration alone.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Separate the dimension from the unscaled antipodal reading. -/
theorem antipodal_dimension (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ)
    (c : Part) (X : Observable) (n : ℕ) :
    antipodal ν Δ c X n = Δ⁻¹ * antipodal ν 1 c X n := by
  simp only [antipodal, div_eq_mul_inv, mul_inv, inv_one]
  ring

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B Δ' B' : ℝ}
    {z z' : Spacing → Spacing} {D D' : Calibration} {c : Part} {X : Observable}

theorem dimension_ne (h : Calibrated ν Δ B z D) : Δ ≠ 0 := by
  rintro rfl
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨n, hn⟩ := (hcal .diagonal).2.1.exists
  rw [antipodal_dimension, inv_zero, zero_mul] at hn
  exact ((hcal .diagonal).1 n).ne' hn

theorem shear_ne (h : Calibrated ν Δ B z D) : B ≠ 0 := by
  rintro rfl
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨n, hn⟩ := (hcal .shear).2.1.exists
  apply ((hcal .shear).1 n).ne'
  simpa only [antipodal, template, stress, mul_zero, div_zero, zero_mul, integral_zero,
    zero_div] using hn

/-- The common unscaled reading identifies the factor ratio between two units. -/
theorem antipodal_change (h : Calibrated ν Δ B z D) (Δ' : ℝ)
    (c : Part) (X : Observable) (n : ℕ) :
    antipodal ν Δ' c X n = Δ / Δ' * antipodal ν Δ c X n := by
  rw [antipodal_dimension ν Δ', antipodal_dimension ν Δ, ← mul_assoc, div_mul_eq_mul_div,
    mul_inv_cancel₀ h.dimension_ne, one_div]

theorem tendsto_factor_ratio (h : Calibrated ν Δ B z D) (h' : Calibrated ν Δ' B' z' D')
    (c : Part) :
    Tendsto (fun n => D.factor c n / D'.factor c n) atTop
      (𝓝 (Δ' / Δ * D'.coefficient c (template Δ B z (D.base c) (polarization c)))) := by
  have hm := h'.tendsto_ratio (admissible_template Δ B z (D.base c) c)
  obtain ⟨_, _, hcal⟩ := h
  refine (hm.const_mul (Δ' / Δ)).congr' ?_
  filter_upwards [(hcal c).2.1] with n hn
  rw [hn, h'.antipodal_change Δ, mul_div_assoc]

/-- Normalization in any other calibration is the original one times the new
coefficient of the original reference. The rule holds for all signed probes. -/
theorem coefficient_change (h : Calibrated ν Δ B z D) (h' : Calibrated ν Δ' B' z' D')
    (hX : Admissible c X) :
    D'.coefficient c X = D.coefficient c X *
      D'.coefficient c (template Δ B z (D.base c) (polarization c)) := by
  have hh := (h.tendsto_ratio hX).mul
    (h'.tendsto_ratio (admissible_template Δ B z (D.base c) c))
  have he := h.antipodal_change Δ'
  obtain ⟨_, _, hcal⟩ := h
  refine tendsto_nhds_unique (h'.tendsto_ratio hX) (hh.congr' ?_)
  filter_upwards [(hcal c).2.1] with n hn
  have hp := (hcal c).1 n
  rw [he c X, he c (template Δ B z (D.base c) (polarization c)), ← hn]
  field_simp

theorem coefficient_product (h : Calibrated ν Δ B z D) (h' : Calibrated ν Δ' B' z' D')
    (c : Part) :
    D.coefficient c (template Δ' B' z' (D'.base c) (polarization c)) *
      D'.coefficient c (template Δ B z (D.base c) (polarization c)) = 1 := by
  rw [← h.coefficient_change h' (admissible_template Δ' B' z' (D'.base c) c)]
  obtain ⟨_, _, hcal⟩ := h'
  exact (hcal c).2.2.2.1

/-- The transition ratio has a strictly positive limit, including references
selected before knowing whether a constant normalization is available. -/
theorem factor_ratio_pos (h : Calibrated ν Δ B z D) (h' : Calibrated ν Δ' B' z' D')
    (c : Part) :
    0 < Δ' / Δ * D'.coefficient c (template Δ B z (D.base c) (polarization c)) := by
  have ht := h.tendsto_factor_ratio h' c
  have hp := h.coefficient_product h' c
  have hne := (mul_ne_zero_iff.mp (hp.trans_ne one_ne_zero)).2
  have hn := mul_ne_zero (div_ne_zero h'.dimension_ne h.dimension_ne) hne
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨_, _, hcal'⟩ := h'
  exact lt_of_le_of_ne (ge_of_tendsto ht (.of_forall fun n =>
    div_nonneg ((hcal c).1 n).le ((hcal' c).1 n).le)) hn.symm

/-- The power saving gives an unscaled error tending to zero, including
when the leading coefficient vanishes. -/
theorem tendsto_antipodal_sub (h : Calibrated ν Δ B z D) (hX : Admissible c X) :
    Tendsto (fun n => antipodal ν Δ c X n - D.coefficient c X * D.factor c n)
      atTop (𝓝 0) := by
  obtain ⟨η, hη, hcal⟩ := h
  obtain ⟨_, _, _, _, _, _, _, he⟩ := hcal c
  obtain ⟨A, _, hA⟩ := (he X hX _).mp rfl
  have ht := ((tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop).const_mul A
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hA] with n hn
  rw [sub_zero, Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (mul_nonneg (by positivity)
    (prediction_nonneg _ _))).trans hn

/-- The comparison between two references retains a power gain in the
absolute error of the factors. This is not a rate of convergence to a
constant for either individual factor. -/
theorem reference_powerSaving (h : Calibrated ν Δ B z D)
    (h' : Calibrated ν Δ' B' z' D') (c : Part) :
    let X := template Δ B z (D.base c) (polarization c)
    let Y := template Δ' B' z' (D'.base c) (polarization c)
    let b := D'.coefficient c X
    ∃ η : ℝ, 0 < η ∧ ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 3 * prediction (X - b • Y) n +
        |D.factor c n - Δ' / Δ * b * D'.factor c n| ≤ A * (n : ℝ) ^ (-η) := by
  let X := template Δ B z (D.base c) (polarization c)
  let Y := template Δ' B' z' (D'.base c) (polarization c)
  have hc := h'.antipodal_change Δ c X
  obtain ⟨_, _, hcal⟩ := h
  obtain ⟨η, hη, hcal'⟩ := h'
  obtain ⟨_, _, _, _, _, _, _, he⟩ := hcal' c
  obtain ⟨A, hA, ha⟩ := (he X (admissible_template _ _ _ _ _) _).mp rfl
  refine ⟨η, hη, (1 + |Δ' / Δ|) * A, by positivity, ?_⟩
  filter_upwards [(hcal c).2.1, ha] with n hn hh
  change D.factor c n = antipodal ν Δ c X n at hn
  rw [hn, hc n, mul_assoc (Δ' / Δ) _ (D'.factor c n), ← mul_sub, abs_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1 + |Δ' / Δ|))
  have hn₁ := mul_nonneg (show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity)
    (prediction_nonneg (X - D'.coefficient c X • Y) n)
  have hn₂ := abs_nonneg (antipodal ν Δ' c X n - D'.coefficient c X * D'.factor c n)
  linarith [mul_nonneg (abs_nonneg (Δ' / Δ)) hn₁]

theorem transfer_limit (h : Calibrated ν Δ B z D) (h' : Calibrated ν Δ' B' z' D')
    {l : ℝ} (hl : 0 < l) (ht : Tendsto (D'.factor c) atTop (𝓝 l)) :
    let r := Δ' / Δ * D'.coefficient c (template Δ B z (D.base c) (polarization c))
    0 < r * l ∧ Tendsto (D.factor c) atTop (𝓝 (r * l)) := by
  have hu := (h.tendsto_factor_ratio h' c).mul ht
  have hp := h.factor_ratio_pos h' c
  obtain ⟨_, _, hcal⟩ := h'
  exact ⟨mul_pos hp hl, hu.congr fun n => div_mul_cancel₀ _ ((hcal c).1 n).ne'⟩

/-- Existence of positive limiting units is a property of the underlying
lattice state. It can be tested before identifying the continuum tensor. -/
theorem factor_limit_iff_same_state (h : Calibrated ν Δ B z D)
    (h' : Calibrated ν Δ' B' z' D') (c : Part) :
    (∃ l : ℝ, 0 < l ∧ Tendsto (D.factor c) atTop (𝓝 l)) ↔
      ∃ l : ℝ, 0 < l ∧ Tendsto (D'.factor c) atTop (𝓝 l) := by
  constructor
  · rintro ⟨_, hl, ht⟩
    exact ⟨_, h'.transfer_limit h hl ht⟩
  · rintro ⟨_, hl, ht⟩
    exact ⟨_, h.transfer_limit h' hl ht⟩

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
