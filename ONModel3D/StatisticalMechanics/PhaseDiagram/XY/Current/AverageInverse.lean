module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.AverageTail

/-! A root may have an arbitrary successor or predecessor on inadmissible
configurations. Only the almost sure inverse identity is needed to identify
the two invariant conditional expectations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory MeasurableSpace
open scoped Topology

/-- The deterministic splice argument also applies to separately defined
successor and predecessor maps. -/
theorem eq_of_spliced_birkhoffAverage_maps {α : Type*} {f p : α → α} {g : α → ℝ}
    {x z w : α} {r s t : ℝ} {a b c d : ℕ}
    (hpast : ∀ᶠ n : ℕ in atTop, g (p^[n + a] x) = g (p^[n + b] w))
    (hfuture : ∀ᶠ n : ℕ in atTop, g (f^[n + c] z) = g (f^[n + d] w))
    (hx : Tendsto (birkhoffAverage ℝ p g · x) atTop (𝓝 r))
    (hz : Tendsto (birkhoffAverage ℝ f g · z) atTop (𝓝 s))
    (hw : Tendsto (birkhoffAverage ℝ f g · w) atTop (𝓝 t) ∧
      Tendsto (birkhoffAverage ℝ p g · w) atTop (𝓝 t)) : r = s :=
  (tendsto_nhds_unique (tendsto_birkhoffAverage_of_tail hpast hx) hw.2).trans
    (tendsto_nhds_unique hw.1 (tendsto_birkhoffAverage_of_tail hfuture hz))

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f p : α → α} {g : α → ℝ}

/-- A measurable predecessor of a measure-preserving successor is itself
measure-preserving as soon as the left inverse identity holds almost everywhere. -/
theorem measurePreserving_of_ae_leftInverse (hf : MeasurePreserving f μ μ)
    (hp : Measurable p) (hl : ∀ᵐ x ∂μ, p (f x) = x) : MeasurePreserving p μ μ := by
  have h : p ∘ f =ᵐ[μ] id := hl
  have hm := ((MeasurePreserving.id μ).congr (hp.comp hf.measurable) h.symm).map_of_comp hp
    hf.measurable
  rwa [hf.map_eq] at hm

variable [IsFiniteMeasure μ]

/-- The event need only be invariant up to null sets. -/
theorem setIntegral_eq_of_tendsto_birkhoffAverage_ae (hf : MeasurePreserving f μ μ)
    (hg : Integrable g μ) {s : Set α} (hs : NullMeasurableSet s μ) (hfs : f ⁻¹' s =ᵐ[μ] s)
    {u : α → ℝ} (hu : ∀ᵐ x ∂μ.restrict s, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (u x))) :
    ∫ x in s, g x ∂μ = ∫ x in s, u x ∂μ := by
  obtain ⟨t,ht,hte,hft⟩ :=
    hf.quasiMeasurePreserving.exists_preimage_eq_of_preimage_ae hf.measurable hs hfs
  rw [← Measure.restrict_congr_set hte] at hu ⊢
  exact setIntegral_eq_of_tendsto_birkhoffAverage hf hg ht hft hu

private theorem ae_le_of_invariant_limits (hf : MeasurePreserving f μ μ)
    (hp : MeasurePreserving p μ μ) (hg : Integrable g μ)
    (hu : ∀ᵐ x ∂μ, μ[g | invariants f] (p x) = μ[g | invariants f] x)
    (hv : ∀ᵐ x ∂μ, μ[g | invariants p] (f x) = μ[g | invariants p] x) :
    μ[g | invariants f] ≤ᵐ[μ] μ[g | invariants p] := by
  let u := μ[g | invariants f]
  let v := μ[g | invariants p]
  have hum : Measurable[invariants f] u := stronglyMeasurable_condExp.measurable
  have hvm : Measurable[invariants p] v := stronglyMeasurable_condExp.measurable
  let s := {x | v x < u x}
  have hs : MeasurableSet s := measurableSet_lt (hvm.mono (invariants_le p) le_rfl)
    (hum.mono (invariants_le f) le_rfl)
  have hfs : f ⁻¹' s =ᵐ[μ] s := by
    filter_upwards [hv] with x hx
    change v (f x) < u (f x) ↔ v x < u x
    have he : u (f x) = u x := congrFun (comp_eq_of_measurable_invariants hum) x
    rw [he,show v (f x) = v x from hx]
  have hps : p ⁻¹' s =ᵐ[μ] s := by
    filter_upwards [hu] with x hx
    change v (p x) < u (p x) ↔ v x < u x
    have he : v (p x) = v x := congrFun (comp_eq_of_measurable_invariants hvm) x
    rw [he,show u (p x) = u x from hx]
  have hi : (∫ x in s, v x ∂μ) = ∫ x in s, u x ∂μ :=
    (setIntegral_eq_of_tendsto_birkhoffAverage_ae hp hg hs.nullMeasurableSet hps
      (ae_restrict_of_ae (ae_tendsto_birkhoffAverage hp hg))).symm.trans
        (setIntegral_eq_of_tendsto_birkhoffAverage_ae hf hg hs.nullMeasurableSet hfs
          (ae_restrict_of_ae (ae_tendsto_birkhoffAverage hf hg)))
  have hle : v ≤ᵐ[μ.restrict s] u :=
    ae_restrict_of_forall_mem hs fun _ hx => le_of_lt hx
  have he := (integral_eq_iff_of_ae_le integrable_condExp.restrict
    integrable_condExp.restrict hle).mp hi
  filter_upwards [(ae_restrict_iff' hs).mp he] with x hx
  exact le_of_not_gt fun h => h.ne (hx h)

/-- The two averages have the same almost sure limit even if the two maps
are only inverse on the actual samples. -/
theorem ae_tendsto_birkhoffAverage_of_ae_leftInverse (hf : MeasurePreserving f μ μ)
    (hp : Measurable p) (hl : ∀ᵐ x ∂μ, p (f x) = x) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (birkhoffAverage ℝ f g · x) atTop (𝓝 (μ[g | invariants f] x)) ∧
      Tendsto (birkhoffAverage ℝ p g · x) atTop (𝓝 (μ[g | invariants f] x)) := by
  have hpm := measurePreserving_of_ae_leftInverse hf hp hl
  have hu : ∀ᵐ x ∂μ, μ[g | invariants f] (p x) = μ[g | invariants f] x := by
    let u := μ[g | invariants f]
    have hm : Measurable[invariants f] u := stronglyMeasurable_condExp.measurable
    have hm' := hm.mono (invariants_le f) le_rfl
    suffices h : ∀ᵐ x ∂μ.map f, u (p x) = u x by rwa [hf.map_eq] at h
    refine (ae_map_iff hf.aemeasurable (measurableSet_eq_fun (hm'.comp hp) hm')).mpr ?_
    filter_upwards [hl] with x hx
    change u (p (f x)) = u (f x)
    rw [hx]
    exact (congrFun (comp_eq_of_measurable_invariants hm) x).symm
  have hv : ∀ᵐ x ∂μ, μ[g | invariants p] (f x) = μ[g | invariants p] x := by
    let v := μ[g | invariants p]
    have hm : Measurable[invariants p] v := stronglyMeasurable_condExp.measurable
    filter_upwards [hl] with x hx
    exact (congrFun (comp_eq_of_measurable_invariants hm) (f x)).symm.trans (congrArg v hx)
  filter_upwards [ae_tendsto_birkhoffAverage hf hg,ae_tendsto_birkhoffAverage hpm hg,
    ae_le_of_invariant_limits hf hpm hg hu hv,ae_le_of_invariant_limits hpm hf hg hv hu]
    with x hx hy hxy hyx
  exact ⟨hx,by rwa [le_antisymm hxy hyx]⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
