module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Component
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Current
public import ONModel3D.StatisticalMechanics.ExternalField.Removal.Joint

/-! The phase whose mean points in a fixed direction depends continuously on
the inverse temperature. Hence the kernels of spins and currents and the
contact term are continuous at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open Filter MeasureTheory ProbabilityTheory
open PhaseDiagram ExternalField
open scoped InnerProductSpace Topology

variable {N : ℕ+} {e : Spin N} {ν : ℝ → ProbabilityMeasure (SpinConfiguration N)}

theorem continuousOn_zeroState (e : Spin N) :
    ContinuousOn (fun β : ℝ => zeroState β e) (Set.Ioi 0) := by
  intro β hβ
  refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun _ => Set.mem_univ _) fun μ _ hμ => ?_
  obtain ⟨U,hU,ht⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  have hs : ∀ᶠ b in (U : Filter ℝ), 0 < b := hU self_mem_nhdsWithin
  have hb : Tendsto id (U : Filter ℝ) (𝓝 β) := hU.trans nhdsWithin_le_nhds
  refine (zeroState_iff hβ e μ).mp ⟨?_,?_,?_⟩
  · exact (isClosed_translationInvariant N).mem_of_tendsto ht
      (hs.mono fun b h => (zeroState_spec h e).1)
  · exact (isClosed_gibbs_graph N).mem_of_tendsto (hb.prodMk_nhds ht)
      (hs.mono fun b h => (zeroState_spec h e).2.1)
  · have h1 := ((continuous_magnetization N).tendsto μ).comp ht
    have h2 : Tendsto (fun b => spontaneousMagnetization N b • e.val) (U : Filter ℝ)
        (𝓝 (spontaneousMagnetization N β • e.val)) :=
      ((continuousOn_all N β hβ).tendsto.mono_left hU).smul_const e.val
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hs] with b h
    exact (zeroState_spec h e).2.2.symm

/-- Stationary Gibbs states of maximal mean along one axis form a continuous family. -/
theorem continuousOn_phase (hν : ∀ β : ℝ, 0 < β → IsTranslationInvariant (ν β) ∧
    IsGibbsState β (ν β) ∧ magnetization (ν β) = spontaneousMagnetization N β • e.val) :
    ContinuousOn ν (Set.Ioi 0) :=
  (continuousOn_zeroState e).congr fun β hβ => (zeroState_iff hβ e (ν β)).mp (hν β hβ)

variable {ι : Type*} {l : Filter ι} {β : ι → ℝ} {β₀ : ℝ}
  {μ : ι → ProbabilityMeasure (SpinConfiguration N)}
  {μ₀ : ProbabilityMeasure (SpinConfiguration N)}

theorem tendsto_mean (h : Tendsto μ l (𝓝 μ₀)) {f : SpinConfiguration N → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ σ, f σ ∂(μ i).toMeasure) l (𝓝 (∫ σ, f σ ∂μ₀.toMeasure)) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨f,hf⟩ : C(SpinConfiguration N,ℝ))).tendsto μ₀).comp h

theorem spinKernel_eq (ν : ProbabilityMeasure (SpinConfiguration N))
    (ht : IsTranslationInvariant ν) (u : SpinSpace N) (x : Site) : spinKernel ν u u x =
      (∫ σ, ⟪u,(σ 0).val⟫_ℝ * ⟪u,(σ x).val⟫_ℝ ∂ν.toMeasure) - ⟪u,magnetization ν⟫_ℝ ^ 2 := by
  have hc (y : Site) : Continuous fun σ : SpinConfiguration N => ⟪u,(σ y).val⟫_ℝ :=
    continuous_const.inner (Ward.continuous_site y)
  have hm (y : Site) : (∫ σ, ⟪u,(σ y).val⟫_ℝ ∂ν.toMeasure) = ⟪u,magnetization ν⟫_ℝ := by
    rw [integral_inner ((Ward.continuous_site y).integrable_of_hasCompactSupport
      (.of_compactSpace _)) u,Ward.mean_site ht y]
  have h := covariance_eq_sub (μ := ν.toMeasure)
    ((hc 0).memLp_of_hasCompactSupport (.of_compactSpace _))
    ((hc x).memLp_of_hasCompactSupport (.of_compactSpace _))
  unfold covariance at h
  rw [hm,hm] at h
  simp only [spinKernel,inner_sub_right]
  rw [h,pow_two]
  rfl

theorem tendsto_spinKernel (h : Tendsto μ l (𝓝 μ₀))
    (ht : ∀ᶠ i in l, IsTranslationInvariant (μ i)) (ht₀ : IsTranslationInvariant μ₀)
    (u : SpinSpace N) (x : Site) :
    Tendsto (fun i => spinKernel (μ i) u u x) l (𝓝 (spinKernel μ₀ u u x)) := by
  have h1 := tendsto_mean h (f := fun σ => ⟪u,(σ 0).val⟫_ℝ * ⟪u,(σ x).val⟫_ℝ)
    ((continuous_const.inner (Ward.continuous_site 0)).mul
      (continuous_const.inner (Ward.continuous_site x)))
  have hi : Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) =>
      ⟪u,magnetization ν⟫_ℝ := continuous_const.inner (continuous_magnetization N)
  have h2 := (hi.tendsto μ₀).comp h
  rw [spinKernel_eq μ₀ ht₀]
  refine (h1.sub (h2.pow 2)).congr' ?_
  filter_upwards [ht] with i hi
  rw [spinKernel_eq (μ i) hi]
  rfl

theorem tendsto_pairing (h : Tendsto μ l (𝓝 μ₀)) (hβ : Tendsto β l (𝓝 β₀))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (i : Fin 3) (x : Site) :
    Tendsto (fun a => Ward.pairing (β a) (μ a) T T i i x) l
      (𝓝 (Ward.pairing β₀ μ₀ T T i i x)) := by
  have he (b : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
      Ward.pairing b ν T T i i x = b ^ 2 * Ward.pairing 1 ν T T i i x := by
    unfold Ward.pairing current
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    ring
  simp only [he (β _) (μ _),he β₀ μ₀]
  exact (hβ.pow 2).mul (tendsto_mean h
    ((Ward.continuous_current i 0).mul (Ward.continuous_current i x)))

theorem tendsto_contact (h : Tendsto μ l (𝓝 μ₀)) (hβ : Tendsto β l (𝓝 β₀))
    (T : SpinSpace N →L[ℝ] SpinSpace N) (i : Fin 3) :
    Tendsto (fun a => Ward.contact (β a) (μ a) T T i) l (𝓝 (Ward.contact β₀ μ₀ T T i)) :=
  hβ.mul (tendsto_mean h ((T.continuous.comp (Ward.continuous_site 0)).inner
    (T.continuous.comp (Ward.continuous_site _))))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
