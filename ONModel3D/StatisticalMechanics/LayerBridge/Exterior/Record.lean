module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Recording any measurable function of the exterior can only decrease
the information in the resampling coupling, os/vector/surface.md, lines 98–105. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open MeasureTheory ProbabilityTheory

variable {N : ℕ+} {β : ℝ} {Ω : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {A : Type*} [MeasurableSpace A] {O : SpinConfiguration N → A}

private theorem map_record (B : Finset Site) (hμ : Surface.Updates β Ω μ)
    (ho : Measurable O) (hd : DependsOn O (Ω : Set Site)ᶜ) :
    (joint β Ω B μ).map (Prod.map O id) = μ.toMeasure.map (fun σ => (O σ, read B σ)) := by
  have hr := (continuous_read (N := N) B).measurable
  rw [joint, Measure.map_map (ho.prodMap measurable_id) (measurable_id.prodMap hr)]
  let f (z : SpinConfiguration N × SpinConfiguration N) := (O z.1, read B z.2)
  let g (σ : SpinConfiguration N) := (O σ, read B σ)
  have hf : Measurable f := ho.prodMap hr
  have hg : Measurable g := ho.prodMk hr
  refine Eq.trans (b := (specification N β Ω ∘ₘ μ.toMeasure).map g) ?_
    (congrArg (fun ρ : Measure (SpinConfiguration N) => ρ.map g) hμ)
  change (μ.toMeasure ⊗ₘ specification N β Ω).map f = _
  ext S hs
  rw [Measure.map_apply hf hs, Measure.map_apply hg hs, Measure.compProd_apply (hf hs),
    Measure.bind_apply (hg hs) (specification N β Ω).aemeasurable]
  refine lintegral_congr fun σ => ?_
  change (updateLaw β Ω σ).toMeasure (Prod.mk σ ⁻¹' (f ⁻¹' S)) =
    (updateLaw β Ω σ).toMeasure (g ⁻¹' S)
  rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_fill Ω σ).measurable (measurable_prodMk_left (hf hs)),
    Measure.map_apply (continuous_fill Ω σ).measurable (hg hs)]
  congr 1
  ext η
  have he : O (fillRegion Ω σ η) = O σ := hd fun x hx =>
    dite_eq_right (show x ∉ Ω from hx)
  simp only [Set.mem_preimage, f, g, he]

theorem information_le_joint (B : Finset Site) (hμ : Surface.Updates β Ω μ)
    (ho : Measurable O) (hd : DependsOn O (Ω : Set Site)ᶜ) :
    information B μ O ≤ InformationTheory.klDiv (joint β Ω B μ) (independent B μ) := by
  have h := InformationTheory.klDiv_map_le (joint β Ω B μ) (independent B μ)
    (ho.prodMap measurable_id)
  rwa [map_record B hμ ho hd, independent, ← Measure.map_prod_map _ _ ho measurable_id,
    Measure.map_id] at h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
