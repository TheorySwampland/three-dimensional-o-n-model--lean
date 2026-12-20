module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.BlockBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Extreme

/-! The local block estimate persists at any periodic limit. For the
opposite inequality, minimizing a fixed continuous reading over stationary
Gibbs laws reduces the assertion to the ergodic laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration N)}

def blockMoment (S : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  ∫ σ, ‖blockMean S σ‖ ^ 2 ∂ν.toMeasure

theorem continuous_blockMoment (N : ℕ+) (S : Finset Site) :
    Continuous (blockMoment (N := N) S) :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,(continuous_blockMean N S).norm.pow 2⟩ : C(SpinConfiguration N,ℝ))

theorem blockMean_stationary (ht : IsTranslationInvariant ν) (S : Finset Site)
    (hs : S.Nonempty) :
    (∫ σ, blockMean S σ ∂ν.toMeasure) = magnetization ν := by
  have he (x : Site) : (∫ σ, (σ x).val ∂ν.toMeasure) = magnetization ν := by
    have h := integral_map (ht x).aemeasurable (continuous_spin N 0).aestronglyMeasurable
    rw [(ht x).map_eq] at h
    simpa only [magnetization,add_zero] using h.symm
  unfold blockMean
  rw [integral_smul, integral_finsetSum _ (fun x _ => integrable_spin ν x)]
  simp only [he,Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ (by exact_mod_cast Finset.card_ne_zero.mpr hs) _

theorem blockMoment_lower (ht : IsTranslationInvariant ν) (S : Finset Site) (hs : S.Nonempty) :
    ‖magnetization ν‖ ^ 2 ≤ blockMoment S ν := by
  have hc : ConvexOn ℝ Set.univ (fun x : SpinSpace N => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  rw [← blockMean_stationary ht S hs]
  have hh := continuous_blockMean N S
  exact hc.map_integral_le ((continuous_norm.pow 2).continuousOn) isClosed_univ
    (Eventually.of_forall fun _ => Set.mem_univ _)
    (hh.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hh.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

theorem blockMoment_lower_of_length
    (hl : ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsErgodicGibbsState β μ →
      ‖magnetization μ‖ = spontaneousMagnetization N β)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (S : Finset Site) (hs : S.Nonempty) :
    spontaneousMagnetization N β ^ 2 ≤ blockMoment S ν := by
  let F : C(SpinConfiguration N,ℝ) := ⟨fun σ => ‖blockMean S σ‖^2,
    (continuous_blockMean N S).norm.pow 2⟩
  obtain ⟨μ,hμ,hb⟩ := exists_ergodic_max β (-F)
  have he := hb ν ht hg
  simp only [readings,ContinuousMap.neg_apply,integral_neg,neg_le_neg_iff] at he
  rw [← hl μ hμ]
  exact (blockMoment_lower hμ.2.1 S hs).trans he

theorem blockMoment_torus {S : Finset Site} (h : Set.InjOn (dyadicProjection k) (S : Set Site))
    (β : ℝ) (N : ℕ+) :
    blockMoment S (torusState N β (dyadicProjection k)) =
      ∫ η, ‖blockMean (S.image (dyadicProjection k)) η‖ ^ 2
        ∂(torusLaw N β (dyadicProjection k)).toMeasure := by
  rw [blockMoment,torusState,integral_periodLaw _ _ (F := fun σ => ‖blockMean S σ‖ ^ 2)
    ((continuous_blockMean N S).norm.pow 2)]
  apply integral_congr_ae
  filter_upwards with η
  rw [blockMean,blockMean, Finset.card_image_of_injOn h,Finset.sum_image h]
  rfl

/-- Every fixed-temperature periodic cluster point satisfies a local upper
bound, without assuming equality of magnetization lengths or uniqueness. -/
theorem exists_blockMoment_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ+) (β : ℝ), 0 < β →
      ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      MapClusterPt ν atTop (fun k => torusState N β (dyadicProjection k)) →
      ∀ r, blockMoment (cube r) ν ≤ spontaneousMagnetization N β ^ 2 +
        (N : ℝ) * (C / isingDyadicSide r / β) := by
  obtain ⟨C,hC,hb⟩ := exists_blockGreen_bound
  refine ⟨C,hC,?_⟩
  intro N β hβ ν hν r
  obtain ⟨ht,hg⟩ := gibbs_of_torus_cluster (t := fun _ => β) tendsto_const_nhds
    eventually_injOn_dyadic hν
  rw [← sub_le_iff_le_add]
  apply sq_spontaneousMagnetization_ge ht hg
  intro H hH
  rw [sub_le_iff_le_add]
  let G : C(SpinConfiguration N,ℝ) := ⟨fun σ => ‖H σ‖^2,H.continuous.norm.pow 2⟩
  have hc : IsClosed {ρ : ProbabilityMeasure (SpinConfiguration N) |
      blockMoment (cube r) ρ ≤ (∫ σ, ‖H σ‖^2 ∂ρ.toMeasure) +
        (N : ℝ) * (C / isingDyadicSide r / β)} :=
    isClosed_le (continuous_blockMoment N _)
      ((ProbabilityMeasure.continuous_integral_continuousMap G).add continuous_const)
  apply hc.mem_of_mapClusterPt hν
  filter_upwards [eventually_injOn_dyadic (cube r),eventually_ge_atTop r] with k hk hkr
  let B := (cube r).image (dyadicProjection k)
  have he : B.card = isingDyadicSide r ^ 3 :=
    (Finset.card_image_of_injOn hk).trans (cube_card r)
  have hg' : blockGreen B ≤ C / isingDyadicSide r := hb r k hkr B he
  have hn : B.Nonempty := (cube_nonempty r).image _
  exact (blockMoment_torus hk β N).trans_le
    ((blockMean_bound hβ hn N).trans (add_le_add
      (integral_torusMean_le_test _ (stationary_torusLaw _ _ _) hH)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg' hβ.le) (by positivity))))

theorem exists_stationary_block_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ+) (β : ℝ), 0 < β →
      ∃ ν : ProbabilityMeasure (SpinConfiguration N),
        IsTranslationInvariant ν ∧ IsGibbsState β ν ∧
        ∀ r, blockMoment (cube r) ν ≤ spontaneousMagnetization N β ^ 2 +
          (N : ℝ) * (C / isingDyadicSide r / β) := by
  obtain ⟨C,hC,hb⟩ := exists_blockMoment_upper
  refine ⟨C,hC,?_⟩
  intro N β hβ
  obtain ⟨ν,φ,hφ,hu,ht,hg,_⟩ := exists_dyadic_limit N (β := β)
    (t := fun _ => β) tendsto_const_nhds
  exact ⟨ν,ht,hg,hb N β hβ ν (hu.mapClusterPt.of_comp hφ.tendsto_atTop)⟩

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
