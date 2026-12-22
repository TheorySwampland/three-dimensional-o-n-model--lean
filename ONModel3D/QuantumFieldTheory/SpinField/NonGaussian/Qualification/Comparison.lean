module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Exponent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The other scalar comparisons on the selected column. On an
ordinary record the two ratios use the same magnetic denominator.
On a qualified charge radius the box-sum estimate holds at every
integer inner radius with exponent 3 - ρ. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification

open ArmLoss Budget Filter Long.Range MeasureTheory Threshold

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ} {p ρ C : ℝ}

/-- Both ratio comparisons in `ratio/record.md` (2) have the same
constant. The initial radius threshold is uniform over the records. -/
theorem ratio_at_record (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P)
    (hs : Steps (dyadicLog (boxSum ν)) (visitLog ν P) (axialLog ν P))
    (hp : 0 < p) (hρ : 0 ≤ ρ) (hgap : 4 - 3 * p / 2 < ρ)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i in atTop,
      Charge.Regular (amplitude ν) (-ρ) ((2 : ℝ)^ρ) (2^i) →
        amplitude ν (2^i) ≤ B * P (site i)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in atTop, IsRecord (dyadicLog (boxSum ν)) p v →
      axialRatio ν P (2^v) ≤ K * (amplitude ν (2^v) / axial ν (2^v)) ∧
      amplitude ν (2^v) / axial ν (2^v) ≤ K * axialRatio ν P (2^v) := by
  obtain ⟨C, hC, hc⟩ := regular_of_bounds hν hP hs hp hρ hgap hH hlower
  obtain ⟨A, hA, h⟩ := hH
  obtain ⟨U, hU, hu⟩ := visit_upper hν hP hA h
  obtain ⟨D, hD, hd⟩ := weight_at_record hν hP hs hp hρ hgap le_rfl hlower
  refine ⟨max (U*C) D, hD.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [hc] with v hv hr
  have hw := (dyadicWeight_le_weight ..).trans ((regular_iff_weight (by positivity)).mp (hv hr))
  have h₁ := (hu v).trans (mul_le_mul_of_nonneg_left hw hU.le)
  have h₂ := (self_le_weight _ _ (by positivity : 0 < (2 : ℕ)^v)).trans (hd v hr)
  rw [← mul_assoc] at h₁
  rw [axialRatio, ← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right
      (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (amplitude_pos hν _).le))
      (axial_nonneg hν _),
    div_le_div_of_nonneg_right
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hP.pos _).le))
      (axial_nonneg hν _)⟩

/-- A dyadic power bound with additive logarithmic error extends to
all integer radii with the single rounding factor 2^p. -/
theorem regular_of_log {X : ℕ → ℝ} (hX : ∀ n, 0 < X n) (hm : Monotone X)
    (hp : 0 ≤ p) {D : ℝ} {v : ℕ}
    (h : ∀ j ≤ v, dyadicLog X j - dyadicLog X v ≤ D - p * ((v : ℝ) - j)) :
    Charge.Regular X p ((2 : ℝ)^(D+p)) (2^v) := by
  intro r hr hrv
  have hr' : 0 < r := hr
  have hc := logb_div_le_dyadicLog_clog hX hm hp hr'
  have hd := h (Nat.clog 2 r) (Nat.clog_le_of_le_pow hrv)
  rw [Real.logb_div (hX _).ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity)] at hc
  apply (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (hX _)
    (mul_pos (by positivity) (hX _))).mp
  rw [Nat.cast_pow, Nat.cast_two, Real.logb_mul (by positivity) (hX _).ne',
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) (by positivity), logb_two_pow]
  unfold dyadicLog at hc hd
  linarith only [hc, hd]

/-- The inner susceptibility bound following `residence-power.md`
(3), with no hypothesis of regularity at the inner integer radius. -/
theorem mass_of_bounds (hν : IsFreeBoundaryState betaChi ν)
    (hP : Bridge.Arm.IsVisit betaChi P) (hρ : ρ < 3)
    (hH : ∃ A : ℝ, 0 < A ∧ ∀ i v : ℕ, i ≤ v → Bridge.fourPoint ν 0 0 (site i) (site v) ≤
      A * boxDensity ν (2^v) * dyadicWeight (amplitude ν) ρ i)
    (hlower : ∃ B : ℝ, 0 < B ∧ ∀ᶠ v in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^v) →
      amplitude ν (2^v) ≤ B * P (site v)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ v in atTop, Charge.Regular (amplitude ν) (-ρ) C (2^v) →
      Charge.Regular (boxSum ν) (3-ρ) K (2^v) := by
  obtain ⟨A, hA, ha⟩ := inner_of_bounds hν hP hH hlower
  obtain ⟨D, hd⟩ := mass_decay hν hρ hA
  refine ⟨(2 : ℝ)^(D+(3-ρ)), by positivity, ?_⟩
  filter_upwards [ha] with v hv hr
  exact regular_of_log (boxSum_pos hν) (boxSum_mono hν) (sub_nonneg.mpr hρ.le) (hd v (hv hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification
