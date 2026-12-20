module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region

/-! Pass a fixed continuous test of two laws from Gibbs states to laws
obeying the same updates on sufficiently large boxes. See os/vector/surface.md,
lines 3–10 and 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter MeasureTheory

variable {N : ℕ+} {β : ℝ}

theorem gibbs_of_region_cluster {ι : Type*} {l : Filter ι} {w : ι → ℕ}
    {u : ι → ProbabilityMeasure (SpinConfiguration N)} {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hw : Tendsto w l atTop) (hu : ∀ᶠ i in l, InRegion β (box (w i)) (u i))
    (hc : MapClusterPt μ l u) : IsGibbsState β μ := by
  apply (gibbs_iff_specification β μ).mpr
  intro D
  apply updates_iff.mpr
  intro F
  let G : C(SpinConfiguration N,ℝ) := ⟨_, continuous_resample β D F⟩
  refine (isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap F)
    (ProbabilityMeasure.continuous_integral_continuousMap G)).mem_of_mapClusterPt hc ?_
  filter_upwards [hu, hw.eventually (eventually_subset_box D)] with i hi hD
  exact updates_iff.mp (hi D hD) F

theorem eventually_region
    {F : ProbabilityMeasure (SpinConfiguration N) → ProbabilityMeasure (SpinConfiguration N) → ℝ}
    (hf : Continuous (Function.uncurry F)) {c d : ℝ}
    (h : ∀ μ ν, IsGibbsState β μ → IsGibbsState β ν → F μ ν ≤ c) (hd : c < d) :
    ∀ᶠ w : ℕ in atTop, ∀ μ ν, InRegion β (box w) μ → InRegion β (box w) ν → F μ ν ≤ d := by
  rw [eventually_atTop]
  by_contra! hn
  choose w hw hbad using hn
  choose u v hu hv hgt using hbad
  have ht : Tendsto w atTop atTop := tendsto_atTop_mono hw tendsto_id
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun i => (u i, v i)) (by simp)
  have hc₁ := hp.continuousAt_comp continuous_fst.continuousAt
  have hc₂ := hp.continuousAt_comp continuous_snd.continuousAt
  have h₁ := gibbs_of_region_cluster ht (Eventually.of_forall hu) hc₁
  have h₂ := gibbs_of_region_cluster ht (Eventually.of_forall hv) hc₂
  have hle : d ≤ F p.1 p.2 := (isClosed_le continuous_const hf).mem_of_mapClusterPt hp
    (Eventually.of_forall fun i => (hgt i).le)
  exact hd.not_ge (hle.trans (h _ _ h₁ h₂))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
