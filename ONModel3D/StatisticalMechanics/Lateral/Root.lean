module

public import ONModel3D.StatisticalMechanics.Prism.Ends
public import ONModel3D.StatisticalMechanics.LayerChain.Interior
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing

/-! First pass to a long column at fixed cross section and then average
the interior roots, os/vector/surface.md, lines 78–88. The stationary
limit is determined without fixing the state at the center of a column. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open MeasureTheory Filter Prism LayerChain
open scoped Topology

variable {N : ℕ+} {β : ℝ} {k : Fin 3}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Long (β : ℝ) (k : Fin 3) (B : Finset Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∃ τ : SpinConfiguration N, MapClusterPt μ atTop
    (fun m : ℕ => volumeLaw β (column k B (-(m : ℤ)) (2*m)) 0 τ)

theorem exists_long (N : ℕ+) (β : ℝ) (k : Fin 3) (B : Finset Site) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration N), Long β k B μ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let τ : SpinConfiguration N := fun _ => s
  obtain ⟨ρ, _, hρ⟩ := isCompact_univ.exists_mapClusterPt (f := (atTop : Filter ℕ))
    (u := fun m : ℕ => volumeLaw β (column k B (-(m : ℤ)) (2*m)) 0 τ) (by simp)
  exact ⟨ρ, τ, hρ⟩

theorem Long.resample_of_interior {L : ℕ} (h : Long β k (face k L) μ)
    {Λ : Finset Site} (hΛ : neighborhood Λ ⊆ box L) (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, resample β Λ F σ ∂μ.toMeasure := by
  obtain ⟨τ, ht⟩ := h
  let G : C(SpinConfiguration N, ℝ) := ⟨_, continuous_resample β Λ F⟩
  refine (isClosed_eq (ProbabilityMeasure.continuous_integral_continuousMap F)
    (ProbabilityMeasure.continuous_integral_continuousMap G)).mem_of_mapClusterPt ht ?_
  filter_upwards [eventually_ge_atTop L] with m hm
  have he : box L ⊆ column k (face k L) (-(m : ℤ)) (2*m) := by
    rw [← column_face k L]
    intro x hx
    rw [mem_column_iff (face_flat k L)] at hx ⊢
    exact ⟨by omega, by omega, hx.2.2⟩
  exact integral_resample_of_interior β (hΛ.trans he) 0 τ F

variable {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}

theorem gibbs_of_rooted_long_cluster (hc : ∀ n, Long β k (face k (2*n+1)) (u n))
    (ht : MapClusterPt μ atTop (fun n => rooted n (u n))) : IsGibbsState β μ := by
  obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp ht
  apply gibbs_of_eventually_resample tendsto_const_nhds hu
  intro Λ S F
  filter_upwards [(eventually_interior (neighborhood Λ)).filter_mono hU] with n hn
  rw [integral_rooted _ _ (observe F).continuous,
    integral_rooted _ _ (continuous_resample β Λ (observe F))]
  refine congrArg (· / ((box n).card : ℝ)) (Finset.sum_congr rfl fun x hx => ?_)
  have hi : neighborhood (move x Λ) ⊆ box (2*n+1) :=
    (PhaseDiagram.XY.Current.Packing.neighborhood_move_subset x Λ).trans (hn x hx)
  simp_rw [resample_shift]
  exact (hc n).resample_of_interior hi ((observe F).comp ⟨_, continuous_shift x⟩)

theorem tendsto_rooted_long (hc : ∀ n, Long β k (face k (2*n+1)) (u n))
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν) :
    Tendsto (fun n => rooted n (u n)) atTop (𝓝 ν) :=
  tendsto_nhds_of_unique_mapClusterPt fun μ ht =>
    hu μ (stationary_of_rooted_cluster ht) (gibbs_of_rooted_long_cluster hc ht)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
