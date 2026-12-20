module

public import ONModel3D.StatisticalMechanics.Directional.Specification
import ONModel3D.StatisticalMechanics.Cylinder

/-! Limits of finite-volume posteriors obey every finite update
equation of the fixed record. See ising-ii/random.md, line 112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} (M : Channel N β)

theorem posterior_of_cluster {z : M.Record} {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}
    {μ : ProbabilityMeasure (SpinConfiguration N)} (hc : MapClusterPt μ atTop u)
    (he : ∀ B, ∀ᶠ n in atTop, M.Resolves B z (u n)) : M.IsPosterior z μ :=
  fun B => (M.closed_resolves B z).mem_of_mapClusterPt hc (he B)

theorem exists_posterior (z : M.Record) : ∃ μ, M.IsPosterior z μ := by
  obtain ⟨s⟩ := nonempty_of_isProbabilityMeasure (sphereLaw N)
  let σ : SpinConfiguration N := fun _ => s
  let u (n : ℕ) := (M.post (box n) (updateLaw β (box n) σ) z).law
  obtain ⟨μ, _, hc⟩ := isCompact_univ.exists_mapClusterPt
    (f := (atTop : Filter ℕ)) (u := u) (by simp)
  refine ⟨μ, M.posterior_of_cluster hc fun B => ?_⟩
  filter_upwards [eventually_subset_box B] with n hn
  exact M.resolves_of_boundary hn z σ

theorem tendsto_posterior {z : M.Record} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {u : ℕ → ProbabilityMeasure (SpinConfiguration N)}
    (hu : ∀ ν, M.IsPosterior z ν → ν = μ)
    (he : ∀ B, ∀ᶠ n in atTop, M.Resolves B z (u n)) :
    Tendsto u atTop (𝓝 μ) :=
  tendsto_nhds_of_unique_mapClusterPt fun ν hc => hu ν (M.posterior_of_cluster hc he)

end QFTModel.ONModel3D.StatisticalMechanics.Directional.Channel
