module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Positivity

/-! Independent constant killing in growth/cone.md. A zero rate puts the
entire mass at infinity. The comparison with elapsed time also holds
when the prospective stop in the absence of killing can be infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {κ : ℝ} {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the lifetime, with an infinite lifetime at rate zero. -/
def lifetime (κ : ℝ) : Measure ℝ≥0∞ :=
  if κ = 0 then Measure.dirac ∞ else (expMeasure κ).map ENNReal.ofReal

theorem lifetime_probability (hk : 0 ≤ κ) : IsProbabilityMeasure (lifetime κ) := by
  rcases hk.eq_or_lt with he | hp
  · rw [lifetime, ite_eq_left he.symm]
    infer_instance
  · have := isProbabilityMeasure_expMeasure hp
    rw [lifetime, ite_eq_right hp.ne']
    exact ⟨by rw [Measure.map_apply ENNReal.measurable_ofReal
      MeasurableSet.univ]; simp⟩

private theorem exp_survival (hk : 0 < κ) {t : ℝ} (ht : 0 < t) :
    expMeasure κ {s | ENNReal.ofReal t ≤ ENNReal.ofReal s} =
      ENNReal.ofReal (Real.exp (-(κ * t))) := by
  have := isProbabilityMeasure_expMeasure hk
  have : NullSingletonClass (expMeasure κ) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have he : {s | ENNReal.ofReal t ≤ ENNReal.ofReal s} = Ici t := by
    ext s
    simp only [mem_ofPred_eq, mem_Ici, ENNReal.ofReal_le_ofReal_iff', not_le.mpr ht,
      or_false]
  rw [he, ← measure_congr Ioi_ae_eq_Ici, ← compl_Iic, ← ofReal_measureReal,
    measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq hk, ite_eq_left ht.le, sub_sub_cancel]

/-- The survival factor in the killed potential kernel. -/
theorem lifetime_survival (hk : 0 ≤ κ) {t : ℝ} (ht : 0 < t) :
    lifetime κ (Ici (ENNReal.ofReal t)) = ENNReal.ofReal (Real.exp (-(κ * t))) := by
  rcases hk.eq_or_lt with he | hp
  · simp [lifetime, ← he]
  · rw [lifetime, ite_eq_right hp.ne', Measure.map_apply ENNReal.measurable_ofReal measurableSet_Ici]
    exact exp_survival hp ht

private theorem exp_tick (hk : 0 < κ) (t : ℝ≥0∞) :
    expMeasure κ {s | ENNReal.ofReal s ≤ t} =
      ENNReal.ofReal κ * ∫⁻ s, min (ENNReal.ofReal s) t ∂expMeasure κ := by
  have := isProbabilityMeasure_expMeasure hk
  have hzero : expMeasure κ (Ioi 0)ᶜ = 0 := by
    rw [compl_Ioi, ← ofReal_cdf, cdf_expMeasure_eq hk]
    simp
  have hm : MeasurableSet {s | ENNReal.ofReal s ≤ t} :=
    measurableSet_le ENNReal.measurable_ofReal measurable_const
  have he : expMeasure κ = volume.withDensity (exponentialPDF κ) := rfl
  rw [← measure_inter_conull (s := {s | ENNReal.ofReal s ≤ t}) hzero,
    lintegral_eq_lintegral_measure_ofReal_le _ (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  conv_lhs =>
    rw [he, withDensity_apply _ (hm.inter measurableSet_Ioi), ← setLIntegral_indicator hm]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro u hu
  by_cases ht : ENNReal.ofReal u ≤ t
  · rw [indicator_of_mem ht, exponentialPDF_of_nonneg (mem_Ioi.mp hu).le,
      ENNReal.ofReal_mul hk.le, ← exp_survival hk hu]
    simp only [le_min_iff, ht, and_true]
  · rw [indicator_of_notMem ht]
    simp only [le_min_iff, ht, and_false, ofPred_false, measure_empty, mul_zero]

/-- A finite death at or before a deterministic deadline has mass equal
to the rate times the mean of the truncated lifetime. -/
theorem lifetime_tick (hk : 0 ≤ κ) (t : ℝ≥0∞) :
    lifetime κ {u | u < ∞ ∧ u ≤ t} =
      ENNReal.ofReal κ * ∫⁻ u, min u t ∂lifetime κ := by
  rcases hk.eq_or_lt with he | hp
  · simp [lifetime, ← he, Measure.dirac_apply]
  · rw [lifetime, ite_eq_right hp.ne', Measure.map_apply ENNReal.measurable_ofReal
      (show MeasurableSet {u : ℝ≥0∞ | u < ∞ ∧ u ≤ t} from measurableSet_Iio.inter measurableSet_Iic),
      lintegral_map (measurable_id'.min measurable_const) ENNReal.measurable_ofReal]
    have he : ENNReal.ofReal ⁻¹' {u | u < ∞ ∧ u ≤ t} = {s | ENNReal.ofReal s ≤ t} := by
      ext s
      simp
    rw [he]
    exact exp_tick hp t

/-- In the product with the un-killed experiment, use its actual
prospective stop, including all restarts, as the random deadline. -/
theorem death_mass (hk : 0 ≤ κ) (μ : Measure Ω) {T : Ω → ℝ≥0∞} (hT : Measurable T) :
    (μ.prod (lifetime κ)) {p | p.2 < ∞ ∧ p.2 ≤ T p.1} =
      ENNReal.ofReal κ * ∫⁻ p, min p.2 (T p.1) ∂μ.prod (lifetime κ) := by
  have := lifetime_probability hk
  have he : MeasurableSet {p : Ω × ℝ≥0∞ | p.2 < ∞ ∧ p.2 ≤ T p.1} :=
    (measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_le measurable_snd (hT.comp measurable_fst))
  rw [Measure.prod_apply he,
    lintegral_prod (fun p : Ω × ℝ≥0∞ => min p.2 (T p.1)) (by fun_prop),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr_ae (ae_of_all _ fun w => lifetime_tick hk (T w))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone
end
