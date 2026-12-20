module

public import ONModel3D.StatisticalMechanics.CenterKernel.Anomaly
public import ONModel3D.StatisticalMechanics.CenterKernel.Transport
public import ONModel3D.StatisticalMechanics.Prism.Stationary
import Mathlib.Tactic.Linarith

/-! Necessary transport cost at a nonstationary centered cube limit.
A smaller order in just one of the two actual comparisons suffices for
convergence if the stationary Gibbs state is unique. See center-plane/record.md,
lines 58–79, and center-kernel/rigid.md, lines 12–26 via latent.md, line 63. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {ω τ : ℕ → SpinConfiguration N} {k : Fin 3} {m : Mode}

def Comparison.rate (c : Comparison N) :=
  c.transport (c.L/8) (c.L/4) / ((c.L:ℝ) * Real.log (2*c.L))

theorem transport_neighborhood (hβ : 0 < β)
    (hc : MapClusterPt μ atTop (fun L => volumeLaw β (box L) 0 (ω L)))
    (hn : ¬ IsTranslationInvariant μ) (k : Fin 3) :
    ∃ d : ℝ, 0 < d ∧ ∃ U ∈ 𝓝 μ, ∀ᶠ L : ℕ in atTop,
      volumeLaw β (box L) 0 (ω L) ∈ U →
        ∀ (m : Mode) (τ : SpinConfiguration N), d ≤
          (Comparison.mk β k L m (ω L) τ).rate := by
  obtain ⟨δ,hδ,U,hu,he⟩ := gap_neighborhood hβ hc hn k
  refine ⟨δ^4 / (64*β), by positivity,U,hu,?_⟩
  filter_upwards [he,transport_lower (N := N) hβ hδ le_rfl,
    eventually_scale hδ] with L he hl hs hi m τ
  have hL : 0 < (L:ℝ) := zero_lt_one.trans_le hs.1
  have hp : 0 < Real.log (2*(L:ℝ)) := Real.log_pos (by linarith only [hs.1])
  refine (le_div_iff₀ (mul_pos hL hp)).mpr ?_
  rw [← mul_assoc]
  exact hl (Comparison.mk β k L m (ω L) τ) rfl rfl (he hi m τ)

theorem transport_of_limit (hβ : 0 < β) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hc : Tendsto (fun i => volumeLaw β (box (l i)) 0 (ω (l i))) atTop (𝓝 μ))
    (hn : ¬ IsTranslationInvariant μ) (k : Fin 3) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ i in atTop, ∀ (m : Mode) (τ : SpinConfiguration N),
      d ≤ (Comparison.mk β k (l i) m (ω (l i)) τ).rate := by
  obtain ⟨d,hd,U,hu,he⟩ := transport_neighborhood hβ (ω := ω)
    (MapClusterPt.of_comp hl hc.mapClusterPt) hn k
  refine ⟨d,hd,?_⟩
  filter_upwards [hl.eventually he,hc.eventually hu] with i h hi
  exact h hi

theorem stationary_of_transport (hβ : 0 < β)
    (hc : MapClusterPt μ atTop (fun L => volumeLaw β (box L) 0 (ω L)))
    (hd : Tendsto (fun L => (Comparison.mk β k L m (ω L) (τ L)).rate) atTop (𝓝 0)) :
    IsTranslationInvariant μ := by
  by_contra hn
  obtain ⟨d,h,U,hu,he⟩ := transport_neighborhood hβ hc hn k
  have hf := mapClusterPt_iff_frequently.mp hc U hu
  obtain ⟨L,hi,hl,hlt⟩ := (hf.and_eventually (he.and (hd.eventually (Iio_mem_nhds h)))).exists
  exact (not_lt_of_ge (hl hi m (τ L))) hlt

theorem free_of_transport (hβ : 0 < β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hd : Tendsto (fun L => (Comparison.mk β k L m (ω L) (τ L)).rate) atTop (𝓝 0)) :
    IsFreeBoundaryState β ν := by
  rw [isFreeBoundaryState_iff_tendsto _ _ ω]
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hc
  exact hu μ (stationary_of_transport hβ hc hd) (Prism.gibbs_of_centered_cube hc)

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
