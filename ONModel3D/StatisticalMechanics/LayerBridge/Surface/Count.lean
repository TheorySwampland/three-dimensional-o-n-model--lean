module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Subarea
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Sparse
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Cover
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Threshold
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Perpendicular
public import ONModel3D.StatisticalMechanics.Lateral.Detection

/-! Translate counts follow from sparse antisymmetric responses and a
finite cover of the compact set avoiding the reference. This proves
os/vector/surface.md, lines 66–88, equations (4) and (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain PhaseDiagram

variable {N : ℕ+} {β : ℝ} {k : Fin 3} {ρ : State N β}
open Lateral

theorem Subarea.sparse (hs : Subarea N β) (hβ : 0 ≤ β)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = ρ.val)
    {S : Finset Site} (hS : ∀ y ∈ S, y k = 0)
    (a d : C(Pattern N S,ℝ)) (x : Site) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ μ : State N β,
      (∑ y ∈ box L, response (translate y μ.val) (probe β k a d) x ^ 2) ≤ δ * (L:ℝ)^2 := by
  refine sparse_uniform hβ hu ρ.property ?_ hS a d x hδ
  intro ε he
  filter_upwards [hs.gibbs ε he] with L hL μ
  exact hL _ _ μ.property ρ.property

theorem Subarea.rare (hs : Subarea N β) (hβ : 0 < β)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = ρ.val)
    (hp : IsPureGibbsState β ρ.val) {S : Set (State N β)}
    (hc : IsCompact S) (hn : ρ ∉ S) : Rare S := by
  apply rare_of_compact hc
  intro μ hμ
  by_contra hd
  refine hn ((show μ = ρ from Subtype.ext (eq_of_probes hβ μ.property hu hp ?_)) ▸ hμ)
  intro k V hV a d x
  by_contra he
  exact hd (rare_nhds_of_sq
    (F := fun ν : State N β => response ν.val (probe β k a d) x)
    ((continuous_response _ _).comp continuous_subtypeVal)
    (fun _ h => hs.sparse hβ.le hu hV a d x h) he)

theorem Subarea.rare_deviation (hs : Subarea N β) (hβ : 0 < β)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = ρ.val)
    (hp : IsPureGibbsState β ρ.val) (F : C(SpinConfiguration N,ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Rare {μ : State N β |
      δ ≤ |(∫ σ, F σ ∂μ.val.toMeasure) - ∫ σ, F σ ∂ρ.val.toMeasure|} := by
  apply hs.rare hβ hu hp
  · exact (isClosed_le continuous_const
      (((ProbabilityMeasure.continuous_integral_continuousMap F).comp
        continuous_subtypeVal).sub continuous_const).abs).isCompact
  · simp [hδ.not_ge]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
