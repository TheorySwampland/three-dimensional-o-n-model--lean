module

public import ONModel3D.StatisticalMechanics.CenterKernel.Detect
public import ONModel3D.StatisticalMechanics.CenterKernel.OffsetBound
public import ONModel3D.StatisticalMechanics.CenterKernel.Comparison

/-! A nonstationary centered cube limit forces a fixed TV discrepancy in
both column comparisons. It suffices to use the central pair, which is
contained in both first inner windows. See center-plane/record.md,
lines 58–79 and center-kernel/durable.md, lines 25–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

open Prism LayerChain
variable {ω : ℕ → SpinConfiguration N}

private theorem neighborhood_bound {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {x : X} (hx : f x ≠ 0) {M : ℝ} (hm : 0 < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ b, |f y| ≤ M * b → δ ≤ b := by
  have hp := half_pos (abs_pos.mpr hx)
  refine ⟨_,div_pos hp hm,{y | |f x| / 2 < |f y|},
    (isOpen_lt continuous_const hf.abs).mem_nhds (half_lt_self (abs_pos.mpr hx)),?_⟩
  intro y hy b hb
  exact (div_le_iff₀' hm).mpr ((le_of_lt hy).trans hb)

private theorem offset_positive (k : Fin 3) (F G : C(Pattern N S,ℝ)) :
    0 < 2 * ‖pair k 0 F G‖ + 2 * ‖pair k 0 G F‖ + 1 := by positivity

theorem gap_neighborhood (hβ : 0 < β)
    (hc : MapClusterPt μ atTop (fun L => volumeLaw β (box L) 0 (ω L)))
    (hn : ¬ IsTranslationInvariant μ) (k : Fin 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ U ∈ 𝓝 μ, ∀ᶠ L : ℕ in atTop,
      volumeLaw β (box L) 0 (ω L) ∈ U →
        ∀ (m : Mode) (τ : SpinConfiguration N), δ ≤
          (Comparison.mk β k L m (ω L) τ).gap 1 := by
  obtain ⟨S,hS,F,G,h⟩ := exists_offset hβ hc hn k
  obtain ⟨δ,hδ,U,hu,he⟩ := neighborhood_bound (continuous_offset k F G) h (offset_positive k F G)
  refine ⟨δ,hδ,U,hu,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_subset_box S] with L hl hs hi m τ
  have hf : S ⊆ face k L := fun x hx => Finset.mem_filter.mpr ⟨hs hx,hS x hx⟩
  exact he _ hi _ (offset_le hβ.le hl m hf F G (ω L) τ)

theorem gap_of_limit (hβ : 0 < β) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hc : Tendsto (fun i => volumeLaw β (box (l i)) 0 (ω (l i))) atTop (𝓝 μ))
    (hn : ¬ IsTranslationInvariant μ) (k : Fin 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, ∀ (m : Mode) (τ : SpinConfiguration N),
      δ ≤ (Comparison.mk β k (l i) m (ω (l i)) τ).gap 1 := by
  obtain ⟨δ,hδ,U,hu,he⟩ := gap_neighborhood hβ (ω := ω) (MapClusterPt.of_comp hl
    hc.mapClusterPt) hn k
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hl.eventually he,hc.eventually hu] with i h hi
  exact h hi

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
