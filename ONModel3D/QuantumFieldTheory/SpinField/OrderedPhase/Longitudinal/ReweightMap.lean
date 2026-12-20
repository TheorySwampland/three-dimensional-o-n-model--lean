module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Reweight

/-! A positive observation weight can be applied before or after taking a marginal.
A global positive factor cancels in the normalization, so the same comparison
of variance and second moment holds for the reweighted marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory

variable {Ω Λ : Type*} [MeasurableSpace Ω] {W V Z : Λ → ℝ}

theorem tilted_log_mul_const (μ : Measure Ω) (f : Ω → Λ) (hw : ∀ y, 0 < W y)
    {c : ℝ} (hc : 0 < c) :
    μ.tilted (fun x => Real.log (c * W (f x))) =
      μ.tilted (fun x => Real.log (W (f x))) := by
  simp only [Measure.tilted, Real.exp_log (mul_pos hc (hw _)), Real.exp_log (hw _),
    integral_const_mul, mul_div_mul_left _ _ hc.ne']

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [TopologicalSpace Λ] [CompactSpace Λ] [MeasurableSpace Λ] [BorelSpace Λ] {f : Ω → Λ}

theorem reweight_map (μ : ProbabilityMeasure Ω) (hf : Continuous f)
    (hW : Continuous W) (hw : ∀ y, 0 < W y) :
    (reweight (μ.map f) hW hw).toMeasure =
      (μ.toMeasure.tilted (fun x => Real.log (W (f x)))).map f := by
  change (μ.toMeasure.map f).tilted (fun y => Real.log (W y)) = _
  ext s hs
  rw [Measure.map_apply hf.measurable hs, tilted_apply' _ _ hs,
    tilted_apply' _ _ (hf.measurable hs), Measure.restrict_map hf.measurable hs]
  simp only [Real.exp_log (hw _)]
  rw [integral_map hf.measurable.aemeasurable hW.aestronglyMeasurable,
    lintegral_map (hW.measurable.div_const _).ennreal_ofReal hf.measurable]

theorem reweight_map_const (μ : ProbabilityMeasure Ω) (hf : Continuous f)
    (hW : Continuous W) (hw : ∀ y, 0 < W y) {c : ℝ} (hc : 0 < c) :
    (reweight (μ.map f) hW hw).toMeasure =
      (μ.toMeasure.tilted (fun x => Real.log (c * W (f x)))).map f := by
  rw [tilted_log_mul_const μ.toMeasure f hw hc, reweight_map μ hf hW hw]

theorem variance_le_reweight_map (μ : ProbabilityMeasure Ω) (hf : Continuous f)
    (hW : Continuous W) (hw : ∀ y, 0 < W y) (hV : Continuous V) (hZ : Continuous Z)
    {c : ℝ} (hc : 0 < c)
    (he : let ρ := μ.toMeasure.tilted (fun x => Real.log (c * W (f x)))
          variance (V ∘ f) ρ ≤ ∫ x, (Z (f x))^2 ∂ρ) :
    variance V (reweight (μ.map f) hW hw).toMeasure ≤
      ∫ y, (Z y)^2 ∂(reweight (μ.map f) hW hw).toMeasure := by
  have hsq : Continuous (fun y => (Z y)^2) := hZ.pow 2
  rw [reweight_map_const μ hf hW hw hc,
    variance_map hV.measurable.aemeasurable hf.measurable.aemeasurable,
    integral_map hf.measurable.aemeasurable hsq.aestronglyMeasurable]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
