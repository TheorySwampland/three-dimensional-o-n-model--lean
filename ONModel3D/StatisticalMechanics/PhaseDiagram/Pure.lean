module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Tilt
import Mathlib.Topology.Ultrafilter

/-! A pure Gibbs law cannot retain correlations between a fixed observation
and uniformly bounded exterior cylinder tests escaping to infinity. The
argument uses opposite changes of density and compactness, without choosing
regular conditional measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open scoped NNReal

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ι : Type*} {l : Filter ι} {S T : Finset Site}

def midpointLaw (μ ρ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  pairLaw μ ρ (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)

theorem continuous_midpointLaw (N : ℕ+) :
    Continuous fun p : ProbabilityMeasure (SpinConfiguration N) ×
      ProbabilityMeasure (SpinConfiguration N) => midpointLaw p.1 p.2 := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [midpointLaw,integral_pairLaw _ _ _ _ _ F.continuous]
  have h := ProbabilityMeasure.continuous_integral_continuousMap F
  exact (continuous_const.mul (h.comp continuous_fst)).add
    (continuous_const.mul (h.comp continuous_snd))

theorem endpoint_of_pure (hp : IsPureGibbsState β ν)
    {μ ρ : ProbabilityMeasure (SpinConfiguration N)}
    (hm : IsGibbsState β μ) (hr : IsGibbsState β ρ)
    (he : midpointLaw μ ρ = ν) : μ = ν ∧ ρ = ν := by
  have ho : ν.toMeasure ∈ openSegment ℝ≥0 μ.toMeasure ρ.toMeasure := by
    refine ⟨(1/2 : ℝ).toNNReal,(1/2 : ℝ).toNNReal,by norm_num,by norm_num,?_,?_⟩
    · rw [← Real.toNNReal_add (by norm_num) (by norm_num)]
      norm_num
    · exact congrArg ProbabilityMeasure.toMeasure he
  have hx := (mem_extremePoints.mp hp).2 _ ⟨μ,hm,rfl⟩ _ ⟨ρ,hr,rfl⟩ ho
  exact ⟨ProbabilityMeasure.toMeasure_injective hx.1,ProbabilityMeasure.toMeasure_injective hx.2⟩

/-- If a pair of laws always averages to a pure Gibbs law and all cluster
points are Gibbs, each component converges to the same law. -/
theorem tendsto_of_pure_midpoint (hp : IsPureGibbsState β ν)
    {u w : ι → ProbabilityMeasure (SpinConfiguration N)}
    (he : ∀ i, midpointLaw (u i) (w i) = ν)
    (hu : ∀ μ, MapClusterPt μ l u → IsGibbsState β μ)
    (hw : ∀ μ, MapClusterPt μ l w → IsGibbsState β μ) :
    Tendsto u l (𝓝 ν) := by
  have ht : Tendsto (fun i => (u i,w i)) l (𝓝 (ν,ν)) := by
    apply tendsto_nhds_of_unique_mapClusterPt
    intro p h
    have he' : midpointLaw p.1 p.2 = ν :=
      (isClosed_eq (continuous_midpointLaw N) continuous_const).mem_of_mapClusterPt
        h (Eventually.of_forall he)
    have hm := endpoint_of_pure hp (hu p.1 (h.continuousAt_comp continuous_fst.continuousAt))
      (hw p.2 (h.continuousAt_comp continuous_snd.continuousAt)) he'
    exact Prod.ext hm.1 hm.2
  exact (continuous_fst.tendsto _).comp ht

theorem gibbs_of_exterior_tilt_cluster (hg : IsGibbsState β ν)
    {A : ι → Finset Site} (G : ∀ i, C(Pattern N (A i),ℝ))
    (hA : ∀ Λ : Finset Site, ∀ᶠ i in l, Disjoint (A i) Λ) (t : ℝ)
    (ht : ∀ i, |t| * (2 * ‖observe (G i)‖) ≤ 1)
    (μ : ProbabilityMeasure (SpinConfiguration N))
    (hμ : MapClusterPt μ l (fun i => tiltLaw ν (observe (G i)) t (ht i))) :
    IsGibbsState β μ := by
  obtain ⟨U,hU,hu⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  apply gibbs_of_eventually_resample tendsto_const_nhds hu
  intro Λ S F
  filter_upwards [(hA Λ).filter_mono hU] with i hi
  exact resampling_tilt_exterior hg (G i) (ht i) hi F

theorem tendsto_exterior_tilt (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    {A : ι → Finset Site} (G : ∀ i, C(Pattern N (A i),ℝ))
    (hA : ∀ Λ : Finset Site, ∀ᶠ i in l, Disjoint (A i) Λ) (t : ℝ)
    (ht : ∀ i, |t| * (2 * ‖observe (G i)‖) ≤ 1) :
    Tendsto (fun i => tiltLaw ν (observe (G i)) t (ht i)) l (𝓝 ν) := by
  have ht' (i) : |-t| * (2 * ‖observe (G i)‖) ≤ 1 := by simpa only [abs_neg] using ht i
  exact tendsto_of_pure_midpoint hp (fun i => opposite_tilts ν (observe (G i)) (ht i) (ht' i))
    (gibbs_of_exterior_tilt_cluster hg G hA t ht)
    (gibbs_of_exterior_tilt_cluster hg G hA (-t) ht')

/-- The exterior cylinder may vary, subject only to a common supremum bound. -/
theorem tendsto_exterior_covariance (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    (F : C(SpinConfiguration N,ℝ)) {A : ι → Finset Site} (G : ∀ i, C(Pattern N (A i),ℝ))
    (hA : ∀ Λ : Finset Site, ∀ᶠ i in l, Disjoint (A i) Λ)
    (C : ℝ) (hc : 0 ≤ C) (hb : ∀ i, ‖observe (G i)‖ ≤ C) :
    Tendsto (fun i => readings ν (F * observe (G i)) -
      readings ν F * readings ν (observe (G i))) l (𝓝 0) := by
  let t := (2 * C + 1)⁻¹
  have ht0 : 0 < t := by unfold t; positivity
  have ht (i) : |t| * (2 * ‖observe (G i)‖) ≤ 1 := by
    rw [abs_of_pos ht0]
    apply (inv_mul_le_iff₀ (by positivity : 0 < 2*C+1)).mpr
    rw [mul_one]
    linarith only [hb i]
  have h := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto ν).comp
    (tendsto_exterior_tilt hp hg G hA t ht)
  change Tendsto (fun i => readings (tiltLaw ν (observe (G i)) t (ht i)) F) l
    (𝓝 (readings ν F)) at h
  have hu := ((h.sub_const (readings ν F)).div_const t)
  rw [sub_self,zero_div] at hu
  refine hu.congr' (Eventually.of_forall fun i => ?_)
  rw [readings_tiltLaw,add_sub_cancel_left,mul_div_cancel_left₀ _ ht0.ne']

theorem eventually_move_disjoint (T Λ : Finset Site) :
    ∀ᶠ a in cofinite, Disjoint (move a T) Λ := by
  apply eventually_cofinite.mpr
  apply ((Λ ×ˢ T).image fun p => p.1 - p.2).finite_toSet.subset
  intro a h
  obtain ⟨x,hx,hy⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨y,ht,rfl⟩ := Finset.mem_map.mp hx
  exact Finset.mem_image.mpr ⟨(a+y,y), Finset.mem_product.mpr ⟨hy,ht⟩,add_sub_cancel_right a y⟩

theorem tendsto_lagCovariance_of_pure (hp : IsPureGibbsState β ν) (hg : IsGibbsState β ν)
    (F : C(SpinConfiguration N,ℝ)) (G : C(Pattern N T,ℝ)) :
    Tendsto (lagCovariance ν F (observe G)) cofinite (𝓝 0) := by
  let H (a : Site) : C(Pattern N (move a T),ℝ) :=
    ⟨fun η => G (fun i => η (moveIndex a T i)),
      G.continuous.comp (continuous_pi fun i => continuous_apply (moveIndex a T i))⟩
  have hb (a) : ‖observe (H a)‖ ≤ ‖G‖ :=
    ((observe (H a)).norm_le (norm_nonneg _)).mpr (fun _ => G.norm_coe_le_norm _)
  exact tendsto_exterior_covariance hp hg F H (eventually_move_disjoint T) ‖G‖ (norm_nonneg _) hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
