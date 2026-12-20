module

public import ONModel3D.StatisticalMechanics.Prism.Center
public import ONModel3D.StatisticalMechanics.CenterPlane.Cubic

/-! A one-axis test suffices along any sequence of centered free cubes.
Here the tested loss is at a prescribed index, not an average along the
column. See ising-ii/prism/bridge.md, lines 38–54. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open CenterPlane PhaseDiagram.Quenched

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {B S : Finset Site}
  {ρ μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {r : ℕ → ℕ} {τ : ℕ → SpinConfiguration N}

theorem translate_permLaw (e : Equiv.Perm (Fin 3)) (x : Site)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    translate x (permLaw e μ) = permLaw e (translate (permSite e x) μ) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [translate,permLaw,ProbabilityMeasure.toMeasure_map,
    Measure.map_map (continuous_shift _).measurable (continuous_permSpins _).measurable,
    Measure.map_map (continuous_permSpins _).measurable (continuous_shift _).measurable]
  rfl

theorem stationary_of_free_step
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (τ n)))
    (he : translate (Pi.single k 1) μ = μ) : IsTranslationInvariant μ := by
  apply translationInvariant_of_steps
  intro l
  let e := Equiv.swap k l
  have hp := permLaw_of_free_cluster e hc
  have hl := translate_permLaw e (Pi.single l 1) μ
  rw [hp,permSite_step,show e l = k from Equiv.swap_apply_right _ _,he,hp] at hl
  exact hl

theorem gibbs_of_centered_cube
    (hc : MapClusterPt μ atTop (fun n => volumeLaw β (box n) 0 (τ n))) :
    IsGibbsState β μ :=
  gibbs_of_volume_cluster (t := fun _ => β) (Ω := box) (b := fun _ => 0)
    (σ := τ) tendsto_const_nhds eventually_subset_box hc

theorem stationary_of_middle (hβ : 0 < β)
    (hr : Tendsto r atTop atTop)
    (hc : MapClusterPt μ atTop (fun i => volumeLaw β (box (r i+1)) 0 (τ (r i+1))))
    (hd : Tendsto (fun i => middle N hβ.le k (r i)) atTop (𝓝 0)) :
    IsTranslationInvariant μ := by
  have h := MapClusterPt.of_comp (u := fun n => volumeLaw β (box n) 0 (τ n))
    ((tendsto_add_atTop_nat 1).comp hr) hc
  exact stationary_of_free_step h (step_of_middle hβ (gibbs_of_centered_cube h) k hr
    (τ := fun i => τ (r i+1)) hc hd)

theorem tendsto_of_middle (hβ : 0 < β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hr : Tendsto r atTop atTop)
    (hd : Tendsto (fun i => middle N hβ.le k (r i)) atTop (𝓝 0))
    (τ : ℕ → SpinConfiguration N) :
    Tendsto (fun i => volumeLaw β (box (r i+1)) 0 (τ (r i+1))) atTop (𝓝 ν) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hc
  exact hu μ (stationary_of_middle hβ hr (τ := τ) hc hd)
    (gibbs_of_centered_cube (τ := τ) (MapClusterPt.of_comp
      ((tendsto_add_atTop_nat 1).comp hr) hc))

theorem free_of_middle (hβ : 0 < β)
    (hu : ∀ ρ, IsTranslationInvariant ρ → IsGibbsState β ρ → ρ = ν)
    (hd : Tendsto (middle N hβ.le k) atTop (𝓝 0)) :
    IsFreeBoundaryState β ν := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure ν.toMeasure
  rw [isFreeBoundaryState_iff_tendsto _ _ (fun _ => τ)]
  exact (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_of_middle hβ hu (r := id) tendsto_id hd (fun _ => τ))

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
