module

public import ONModel3D.StatisticalMechanics.CenterPlane.Geometry
public import ONModel3D.StatisticalMechanics.Region

/-! Local convergence on a prescribed set of sites and the weak limit
of free cubes along the same radii, center-plane/diamond.md, lines 3–10. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
    {U : Set Site} {r : ℕ → ℕ} {σ : ℕ → SpinConfiguration N}

def ConvergesOn (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (U : Set Site) (r : ℕ → ℕ) : Prop :=
  ∀ S : Finset Site, (S : Set Site) ⊆ U → ∀ F : C(Pattern N S, ℝ),
    Tendsto (fun i => freeExpectation β (r i) S F) atTop
      (𝓝 (∫ ω, observe F ω ∂ν.toMeasure))

theorem ConvergesOn.agrees (h : ConvergesOn β ν U r) (hr : Tendsto r atTop atTop)
    (hc : MapClusterPt μ atTop (fun i => volumeLaw β (box (r i)) 0 (σ (r i)))) :
    AgreesOn μ.toMeasure ν.toMeasure U := by
  apply agreesOn_iff_observe.mpr
  intro S hS F
  have ht := (h S hS F).congr' ((eventually_integral_free β σ S F).symm.comp_tendsto hr)
  have hp := hc.continuousAt_comp
    (ProbabilityMeasure.continuous_integral_continuousMap (observe F)).continuousAt
  exact eq_of_nhds_neBot (hp.clusterPt.mono ht)

theorem ConvergesOn.tendsto (h : ConvergesOn β ν U r) (hr : Tendsto r atTop atTop)
    (σ : ℕ → SpinConfiguration N)
    (hid : ∀ μ, MapClusterPt μ atTop (fun i => volumeLaw β (box (r i)) 0 (σ (r i))) →
      AgreesOn μ.toMeasure ν.toMeasure U → μ = ν) :
    Tendsto (fun i => volumeLaw β (box (r i)) 0 (σ (r i))) atTop (𝓝 ν) :=
  tendsto_nhds_of_unique_mapClusterPt fun μ hc => hid μ hc (h.agrees hr hc)

theorem free_iff_convergesOn_univ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    IsFreeBoundaryState β ν ↔ ConvergesOn β ν Set.univ id :=
  ⟨fun h S _ => h S, fun h S => h S (Set.subset_univ _)⟩

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
