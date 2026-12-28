module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Limit
public import Mathlib.Topology.Metrizable.Basic
import UniqueCFT.Selection.Cluster

/-! Detect limits in a metrizable profile space. To transfer a test
under convergence of profiles, approximate the pair consisting of
the profile and the test on one sequence of genuine times. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open TopologicalSpace

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [MetrizableSpace Z]
  {Y : ℝ → X} {K : Set X} {profile : X → Z}

namespace Trajectory

theorem compact_image (h : Trajectory Y K) (hc : Continuous profile) :
    IsCompact (profile '' K) := by
  let := metrizableSpaceMetric Z
  have ht : UniqueCFT.Selection.CompactTail (profile ∘ Y) := by
    intro t ht
    obtain ⟨k, P, hk, hP⟩ := h.compact t ht
    exact ⟨k, profile P, hk, (hc.tendsto P).comp hP⟩
  suffices profile '' K = UniqueCFT.Selection.clusterSet (profile ∘ Y) by
    rw [this]
    exact ht.cluster_compact
  ext z
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨t, ht, hY⟩ := (h.mem P).mp hP
    exact ⟨t, ht, (hc.tendsto P).comp hY⟩
  · rintro ⟨t, ht, hz⟩
    obtain ⟨P, hP, k, hk, hY⟩ := h.extract ht
    exact ⟨P, hP, tendsto_nhds_unique ((hc.tendsto P).comp hY) (hz.comp hk.tendsto_atTop)⟩

/-- Convergence in the smaller profile topology suffices along actual
sequences, by uniqueness after extraction. -/
theorem lift (h : Trajectory Y K) (hc : Continuous profile) (hi : Function.Injective profile)
    {t : ℕ → ℝ} {P : X} (ht : Tendsto t atTop atTop)
    (hz : Tendsto (profile ∘ Y ∘ t) atTop (𝓝 (profile P))) :
    Tendsto (Y ∘ t) atTop (𝓝 P) := by
  let := metrizableSpaceMetric Z
  refine tendsto_of_subseq_tendsto fun a ha => ?_
  obtain ⟨k, Q, hk, hQ⟩ := h.compact (t ∘ a) (ht.comp ha)
  have he : Q = P := hi (tendsto_nhds_unique ((hc.tendsto Q).comp hQ)
    (hz.comp (ha.comp hk.tendsto_atTop)))
  exact ⟨k, he ▸ hQ⟩

/-- The test on the approximating sequence may depend on time, as long
as it has the indicated limit on every convergent realization. -/
theorem transfer (h : Trajectory Y K) (hc : Continuous profile) (hi : Function.Injective profile)
    {E : Type*} [MetricSpace E] {f : X → E} {g : ℝ → E}
    (hf : ∀ (t : ℕ → ℝ) (P : X), Tendsto t atTop atTop →
      Tendsto (Y ∘ t) atTop (𝓝 P) → Tendsto (g ∘ t) atTop (𝓝 (f P)))
    {u : ℕ → X} {P : X} (hu : ∀ j, u j ∈ K)
    (hz : Tendsto (profile ∘ u) atTop (𝓝 (profile P))) :
    Tendsto (f ∘ u) atTop (𝓝 (f P)) := by
  let := metrizableSpaceMetric Z
  let W (t : ℝ) := (profile (Y t), g t)
  let v (j : ℕ) := (profile (u j), f (u j))
  have hv (j : ℕ) : v j ∈ UniqueCFT.Selection.clusterSet W := by
    obtain ⟨t, ht, hy⟩ := (h.mem _).mp (hu j)
    exact ⟨t, ht, ((hc.tendsto _).comp hy).prodMk_nhds (hf t _ ht hy)⟩
  obtain ⟨t, ht, hd⟩ := UniqueCFT.Selection.exists_time_approximation hv
  have hz' : Tendsto (profile ∘ Y ∘ t) atTop (𝓝 (profile P)) := by
    apply hz.congr_dist
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
    rw [dist_comm, Prod.dist_eq]
    exact le_max_left _ _
  apply (hf t _ ht (h.lift hc hi ht hz')).congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
  rw [Prod.dist_eq]
  exact le_max_right _ _

end Trajectory

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
