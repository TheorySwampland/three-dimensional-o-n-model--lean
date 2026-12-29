module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral comparison under two-sided measure domination -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*}

section

variable [MeasurableSpace α]

private theorem integral_nonneg_compare {μ μ' : Measure α} {c : ℝ} (hc : 0 ≤ c)
    (h : μ' ≤ ENNReal.ofReal c • μ) {f : α → ℝ} (hf : Integrable f μ)
    (hf₀ : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ') ≤ c * (∫ x, f x ∂μ) := by
  calc
    _ ≤ ∫ x, f x ∂ENNReal.ofReal c • μ :=
      integral_mono_measure h (.of_forall hf₀) (hf.smul_measure ENNReal.ofReal_ne_top)
    _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]

private theorem integral_real_upper {μ μ' : Measure α} {c : ℝ} (hc : 1 ≤ c)
    (hμ : μ ≤ ENNReal.ofReal c • μ') (hμ' : μ' ≤ ENNReal.ofReal c • μ)
    {f : α → ℝ} (hf : Integrable f μ) (hf' : Integrable f μ') :
    (∫ x, f x ∂μ') - (∫ x, f x ∂μ) ≤ (c - 1) * (∫ x, |f x| ∂μ) := by
  let p (x : α) := max (f x) 0
  let q (x : α) := max (-f x) 0
  have hp₀ (x : α) : 0 ≤ p x := le_max_right _ _
  have hq₀ (x : α) : 0 ≤ q x := le_max_right _ _
  have hf_eq (x : α) : f x = p x - q x := (max_zero_sub_max_neg_zero_eq_self _).symm
  have habs (x : α) : |f x| = p x + q x := by
    rcases le_total (f x) 0 with h | h
    · simp [p, q, max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
    · simp [p, q, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
  have hp : Integrable p μ := hf.sup (integrable_zero _ _ _)
  have hp' : Integrable p μ' := hf'.sup (integrable_zero _ _ _)
  have hq : Integrable q μ := hf.neg.sup (integrable_zero _ _ _)
  have hq' : Integrable q μ' := hf'.neg.sup (integrable_zero _ _ _)
  have hp_le := integral_nonneg_compare (zero_le_one.trans hc) hμ' hp hp₀
  have hq_le := integral_nonneg_compare (zero_le_one.trans hc) hμ hq' hq₀
  have hq_diff : (∫ x, q x ∂μ) - (∫ x, q x ∂μ') ≤ (c - 1) * (∫ x, q x ∂μ) := by
    by_cases h : (∫ x, q x ∂μ') ≤ (∫ x, q x ∂μ)
    · calc
        _ ≤ (c - 1) * (∫ x, q x ∂μ') := by linarith only [hq_le]
        _ ≤ _ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hc)
    · exact (sub_nonpos.mpr (le_of_not_ge h)).trans
        (mul_nonneg (sub_nonneg.mpr hc) (integral_nonneg hq₀))
  have hsplit {σ : Measure α} (hpi : Integrable p σ) (hqi : Integrable q σ) :
      (∫ x, f x ∂σ) = (∫ x, p x ∂σ) - (∫ x, q x ∂σ) :=
    (integral_congr_ae (.of_forall hf_eq)).trans (integral_sub hpi hqi)
  have habs_int : (∫ x, |f x| ∂μ) = (∫ x, p x ∂μ) + (∫ x, q x ∂μ) :=
    (integral_congr_ae (.of_forall habs)).trans (integral_add hp hq)
  rw [hsplit hp hq, hsplit hp' hq', habs_int]
  linarith only [hp_le, hq_diff]

private theorem integral_real_abs {μ μ' : Measure α} {c : ℝ} (hc : 1 ≤ c)
    (hμ : μ ≤ ENNReal.ofReal c • μ') (hμ' : μ' ≤ ENNReal.ofReal c • μ)
    {f : α → ℝ} (hf : Integrable f μ) (hf' : Integrable f μ') :
    |(∫ x, f x ∂μ') - (∫ x, f x ∂μ)| ≤ (c - 1) * (∫ x, |f x| ∂μ) := by
  refine abs_le.mpr ⟨?_, integral_real_upper hc hμ hμ' hf hf'⟩
  have h := integral_real_upper hc hμ hμ' hf.neg hf'.neg
  change (∫ x, -f x ∂μ') - (∫ x, -f x ∂μ) ≤ (c - 1) * (∫ x, |-f x| ∂μ) at h
  simp only [integral_neg, abs_neg] at h
  linarith only [h]

/-- Two-sided measure domination controls the error in a complex integral. -/
theorem integral_compare (μ μ' : Measure α) {c : ℝ} (hc : 1 ≤ c)
    (hμ : μ ≤ ENNReal.ofReal c • μ') (hμ' : μ' ≤ ENNReal.ofReal c • μ)
    {g : α → ℂ} (hg : Integrable g μ) (hg' : Integrable g μ') :
    ‖(∫ x, g x ∂μ') - (∫ x, g x ∂μ)‖ ≤ 2 * (c - 1) * (∫ x, ‖g x‖ ∂μ) := by
  have hr := integral_real_abs hc hμ hμ' hg.re hg'.re
  have hi := integral_real_abs hc hμ hμ' hg.im hg'.im
  rw [integral_re hg', integral_re hg] at hr
  rw [integral_im hg', integral_im hg] at hi
  have hre : |((∫ x, g x ∂μ') - (∫ x, g x ∂μ)).re| ≤ (c - 1) * (∫ x, ‖g x‖ ∂μ) :=
    hr.trans (mul_le_mul_of_nonneg_left
      (integral_mono hg.re.abs hg.norm (fun x => Complex.abs_re_le_norm (g x))) (sub_nonneg.mpr hc))
  have him : |((∫ x, g x ∂μ') - (∫ x, g x ∂μ)).im| ≤ (c - 1) * (∫ x, ‖g x‖ ∂μ) :=
    hi.trans (mul_le_mul_of_nonneg_left
      (integral_mono hg.im.abs hg.norm (fun x => Complex.abs_im_le_norm (g x))) (sub_nonneg.mpr hc))
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add hre him).trans_eq (by ring))

end

/-- It suffices to compare the masses of events measurable in the observation
sigma algebra when the integrand is strongly measurable there. -/
theorem integral_compare_trim [m₀ : MeasurableSpace α] {m : MeasurableSpace α} (hm : m ≤ m₀)
    (μ μ' : @Measure α m₀) [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {c : ℝ} (hc : 1 ≤ c)
    (hμ : ∀ s, @MeasurableSet α m s → μ.real s ≤ c * μ'.real s)
    (hμ' : ∀ s, @MeasurableSet α m s → μ'.real s ≤ c * μ.real s)
    {g : α → ℂ} (hgm : StronglyMeasurable[m] g) (hg : Integrable g μ) (hg' : Integrable g μ') :
    ‖(∫ x, g x ∂μ') - (∫ x, g x ∂μ)‖ ≤ 2 * (c - 1) * (∫ x, ‖g x‖ ∂μ) := by
  have hc₀ := zero_le_one.trans hc
  have htrim (σ τ : @Measure α m₀) [IsFiniteMeasure σ] [IsFiniteMeasure τ]
      (h : ∀ s, @MeasurableSet α m s → σ.real s ≤ c * τ.real s) :
      (@Measure.trim α m m₀ σ hm) ≤ ENNReal.ofReal c • (@Measure.trim α m m₀ τ hm) := by
    refine (@Measure.le_iff α m _ _).mpr fun s hs => ?_
    rw [_root_.smul_apply, smul_eq_mul, trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs]
    calc
      σ s = ENNReal.ofReal (σ.real s) := (ofReal_measureReal (μ := σ)).symm
      _ ≤ ENNReal.ofReal (c * τ.real s) := ENNReal.ofReal_le_ofReal (h s hs)
      _ = ENNReal.ofReal c * τ s := by
        rw [ENNReal.ofReal_mul hc₀, ofReal_measureReal]
  rw [integral_trim (μ := μ') hm hgm, integral_trim (μ := μ) hm hgm, integral_trim (μ := μ) hm hgm.norm]
  exact integral_compare (μ.trim hm) (μ'.trim hm) hc (htrim μ μ' hμ) (htrim μ' μ hμ')
    (hg.trim hm hgm) (hg'.trim hm hgm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
