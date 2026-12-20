module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Test the exterior-window joint law by first updating the larger
region. The conditional entropy varies continuously with the updated
law, as used in os/vector/surface.md, lines 98–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory ProbabilityTheory Filter

variable {N : ℕ+}

theorem integral_joint (β : ℝ) (Ω B : Finset Site) (μ : ProbabilityMeasure (SpinConfiguration N))
    {F : SpinConfiguration N × Pattern N B → ℝ} (hf : Continuous F) :
    (∫ z, F z ∂joint β Ω B μ) =
      ∫ σ, ∫ τ, F (σ,read B τ) ∂(updateLaw β Ω σ).toMeasure ∂μ.toMeasure := by
  have hr : Continuous (Prod.map (id : SpinConfiguration N → SpinConfiguration N)
      (read (N := N) B)) := continuous_id.prodMap (continuous_read B)
  rw [joint, integral_map hr.measurable.aemeasurable hf.aestronglyMeasurable]
  exact Measure.integral_compProd
    ((hf.comp hr).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem continuous_entropy (β : ℝ) (B : Finset Site)
    (ν : ProbabilityMeasure (SpinConfiguration N)) :
    Continuous (fun μ => Lateral.entropy β B μ ν) := by
  let G : C(ProbabilityMeasure (SpinConfiguration N) × SpinConfiguration N,ℝ) :=
    ⟨fun p => Real.log (windowDensity N B (β,p.1) (read B p.2)) -
      Real.log (windowDensity N B (β,ν) (read B p.2)), by
      have hr := (continuous_read (N := N) B).comp
        (continuous_snd (X := ProbabilityMeasure (SpinConfiguration N)))
      exact ((((windowDensity N B).continuous.comp
        (continuous_const.prodMk continuous_fst)).eval hr).log
          (fun _ => (windowDensity_pos _ _ _).ne')).sub
        (((windowDensity N B (β,ν)).continuous.comp hr).log
          (fun _ => (windowDensity_pos _ _ _).ne'))⟩
  exact continuous_iff_continuousAt.mpr fun _ =>
    tendsto_integral_joint tendsto_id tendsto_id G

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
