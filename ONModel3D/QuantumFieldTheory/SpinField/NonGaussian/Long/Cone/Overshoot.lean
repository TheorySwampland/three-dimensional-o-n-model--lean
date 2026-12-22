module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Scale
public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrate the exit tail of growth/cone.md (4) at the actual radius.
The exit measure contains only unmarked, surviving paths. There is no
upper bound on the overshoot and no need for the scale to be onto. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone

open Filter MeasureTheory Set
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {R : Ω → ℝ}
  {Φ : ℝ → ℝ} {A C D a l B ξ : ℝ}

/-- Integrate an inverse square tail above a positive cutoff. -/
private theorem tail_integral (hA : 0 ≤ A) (ha : 0 < a) :
    (∫⁻ t in Ioi a, ENNReal.ofReal (A / t^2)) = ENNReal.ofReal (A / a) := by
  have hlt : (-2 : ℝ) < -1 := by norm_num
  have hi := (integrableOn_Ioi_rpow_of_lt hlt ha).const_mul A
  have hn : ∀ᵐ t ∂volume.restrict (Ioi a), 0 ≤ A * t ^ (-2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg hA (Real.rpow_nonneg (ha.trans ht).le _)
  have he : (∫ t in Ioi a, A * t ^ (-2 : ℝ)) = A / a := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt ha,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, div_neg, div_one, neg_neg,
      div_eq_mul_inv]
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.rpow_neg (ha.trans ht).le, Real.rpow_two, div_eq_mul_inv]

private theorem layer_bound (hf : AEMeasurable R μ) (hn : 0 ≤ᵐ[μ] R)
    (ha : 0 < a) (hA : 0 ≤ A) (hm : μ univ ≤ ENNReal.ofReal (A / a^2))
    (htail : ∀ t, a < t → μ {w | t < R w} ≤ ENNReal.ofReal (A / t^2)) :
    (∫⁻ w, ENNReal.ofReal (R w) ∂μ) ≤ ENNReal.ofReal (2 * A / a) := by
  have hsplit : Ioc 0 a ∪ Ioi a = Ioi 0 := by
    rw [Ioc_union_Ioi (le_max_right _ _), min_eq_left ha.le]
  rw [lintegral_eq_lintegral_meas_lt μ hn hf, ← hsplit]
  refine (lintegral_union_le _ _ _).trans ?_
  have hsmall : (∫⁻ t in Ioc 0 a, μ {w | t < R w}) ≤ ENNReal.ofReal (A / a) := by
    refine (lintegral_mono fun _ => (measure_mono (subset_univ _)).trans hm).trans ?_
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul' ha.le]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))
  have hlarge : (∫⁻ t in Ioi a, μ {w | t < R w}) ≤ ENNReal.ofReal (A / a) := by
    rw [← tail_integral hA ha]
    exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => htail t ht)
  refine (add_le_add hsmall hlarge).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_div, two_mul]

/-- Transfer the radial tail to the square root of the scale. The case where
the threshold exceeds every value of the scale includes constant killing. -/
theorem Scale.sqrt_tail (h : Scale Φ) (hD : 0 < D) (hR : ∀ᵐ w ∂μ, D ≤ R w)
    (htail : ∀ t, D ≤ t → μ {w | t ≤ R w} ≤ ENNReal.ofReal (A / Φ t))
    (ha : Real.sqrt (Φ D) < a) :
    μ {w | a < Real.sqrt (Φ (R w))} ≤ ENNReal.ofReal (A / a^2) := by
  by_cases hex : ∃ u, D ≤ u ∧ a < Real.sqrt (Φ u)
  · obtain ⟨u, hu, hau⟩ := hex
    have hc := h.continuousOn.sqrt.mono ((fun _ hx => hD.trans_le hx.1) : Icc D u ⊆ Ioi 0)
    obtain ⟨t, htu, he⟩ := intermediate_value_Icc hu hc
      (show a ∈ Icc (Real.sqrt (Φ D)) (Real.sqrt (Φ u)) from ⟨ha.le, hau.le⟩)
    have ht := htu.1
    have hsq : a^2 = Φ t := by
      rw [← he]
      exact Real.sq_sqrt (h.pos (hD.trans_le ht)).le
    rw [hsq]
    refine (measure_mono_ae ?_).trans (htail t ht)
    filter_upwards [hR] with w hw hwa
    by_contra! hn
    exact (not_lt_of_ge ((Real.sqrt_le_sqrt (h.mono (hD.trans_le hw)
      hn.le)).trans_eq he)) hwa
  · refine le_trans (b := μ ∅) (measure_mono_ae ?_) (by simp)
    filter_upwards [hR] with w hw hwa
    exact (hex ⟨R w, hw, hwa⟩).elim

/-- The dependence on the exit scale is a single inverse square root. -/
theorem Scale.exit_sqrt (h : Scale Φ) (hD : 0 < D) (hA : 0 ≤ A)
    (hm : AEMeasurable R μ) (hR : ∀ᵐ w ∂μ, D ≤ R w)
    (htail : ∀ t, D ≤ t → μ {w | t ≤ R w} ≤ ENNReal.ofReal (A / Φ t)) :
    (∫⁻ w, ENNReal.ofReal (Real.sqrt (Φ (R w))) ∂μ) ≤
      ENNReal.ofReal (2 * A / Real.sqrt (Φ D)) := by
  have hpos := h.pos hD
  have hc := h.continuousOn.sqrt.comp_continuous
    (show Continuous (fun t : ℝ => max D t) from continuous_const.max continuous_id)
    (fun t => hD.trans_le (le_max_left D t))
  have hf : AEMeasurable (fun w => Real.sqrt (Φ (R w))) μ := by
    apply (hc.measurable.comp_aemeasurable hm).congr
    filter_upwards [hR] with w hw
    simp only [Function.comp_apply, max_eq_right hw]
  refine layer_bound hf (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    (Real.sqrt_pos.mpr hpos) hA ?_ (fun _ => h.sqrt_tail hD hR htail)
  rw [Real.sq_sqrt hpos.le]
  exact (measure_mono_ae (hR.mono fun _ hw _ => hw)).trans (htail D le_rfl)

/-- Height/cone.md (5), using only the weakened scale inequalities and
the joint tail of an exit before either ringing or death. -/
theorem Scale.overshoot (h : Scale Φ) (hξ : 0 ≤ ξ) (hl : 0 < l) (hB : 1 ≤ B)
    (hD : B * l ≤ 1) (hC : 0 ≤ C) (hm : AEMeasurable R μ) (hR : ∀ᵐ w ∂μ, B * l ≤ R w)
    (htail : ∀ t, B * l ≤ t → μ {w | t ≤ R w} ≤
      ENNReal.ofReal (C * Real.sqrt (Φ l * Φ (B * l)) / Φ t)) :
    (∫⁻ w, ENNReal.ofReal (weight Φ ξ (R w)) ∂μ) ≤
      ENNReal.ofReal (2 * C * B ^ (-ξ) * weight Φ ξ l) := by
  have hb := zero_lt_one.trans_le hB
  have hp := mul_pos hb hl
  have ht := h.exit_sqrt hp (by positivity) hm hR htail
  have hb' : 0 ≤ (B * l) ^ (-ξ) := Real.rpow_nonneg hp.le _
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal ((B * l) ^ (-ξ)) * ENNReal.ofReal (Real.sqrt (Φ (R w))) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hR] with w hw
      rw [← ENNReal.ofReal_mul hb']
      exact ENNReal.ofReal_le_ofReal (h.weight_upper hξ hp hD hw)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right ht _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hb', weight_of_le Φ ξ ((le_mul_of_one_le_left hl.le hB).trans hD),
        Real.sqrt_mul (h.pos hl).le, Real.mul_rpow hb.le hl.le]
      congr 1
      have hn := (Real.sqrt_pos.mpr (h.pos hp)).ne'
      field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone
end
