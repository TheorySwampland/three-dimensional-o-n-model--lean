module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Partition

/-! The cell probabilities are measurable jointly with the signal
parameters. No regular boundary is required for a cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Partition

open MeasureTheory StatisticalMechanics.FixedCenter.Five

variable {W E I X : Type} [Fintype I] [MeasurableSpace E] [MeasurableSpace X]
    {T : X → E → I → ℝ}

private theorem measurable_density (hT : Measurable (Function.uncurry T)) :
    Measurable (fun q : X × (E × (I → ℝ)) => weight (T q.1) q.2) := by
  have hu : Measurable (fun q : X × (E × (I → ℝ)) => (T q.1 q.2.1,q.2.2)) :=
    (hT.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  unfold weight
  simpa only [Function.comp_def] using (Heat.continuous_pdf (ι := I) 1).measurable.comp hu

private theorem measurable_integral (hT : Measurable (Function.uncurry T))
    (ρ : Measure (E × (I → ℝ))) [SFinite ρ] :
    Measurable (fun x => ∫ p, weight (T x) p ∂ρ) :=
  ((measurable_density hT).stronglyMeasurable.integral_prod_right' (ν := ρ)).measurable

theorem mass_measurable [MeasurableSpace W] {π : Measure E} [IsProbabilityMeasure π]
    (P : Partition W I π) (hT : Measurable (Function.uncurry T)) (w : W) :
    Measurable fun x => P.mass (T x) w :=
  measurable_integral hT ((π.prod volume).restrict (P.word ⁻¹' {w}))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Quantize.Partition
