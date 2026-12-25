module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Order.IntermediateValue

/-! Between two limiting expectations, each intermediate value occurs
on arbitrarily fine meshes. Sequential compactness realizes it as the
expectation of another cluster law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling

open Critical Filter MeasureTheory Set
open scoped BoundedContinuousFunction Topology

private theorem preconnected_spacing (d : Spacing) : IsPreconnected (Iic d) := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  have h : Subtype.val '' Iic d = Ioc 0 d.val := by
    ext x
    exact ⟨fun ⟨t, ht, he⟩ => he ▸ ⟨t.property, ht⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
  rw [h]
  exact isPreconnected_Ioc

private theorem vanishing_of_intermediate {u : Spacing → ℝ} {a b : ℕ → Spacing} {x y t : ℝ}
    (hu : ∀ᶠ d in atBot, ContinuousAt u d) (ha : Vanishing a) (hb : Vanishing b)
    (hx : Tendsto (u ∘ a) atTop (𝓝 x)) (hy : Tendsto (u ∘ b) atTop (𝓝 y))
    (ht : t ∈ Ioo x y) : ∃ c : ℕ → Spacing, Vanishing c ∧ ∀ n, u (c n) = t := by
  obtain ⟨d, hd⟩ := eventually_atBot.mp hu
  have hit (n : ℕ) : t ∈ u '' Iic (min (a n) d) := by
    let r := min (a n) d
    have hc : ContinuousOn u (Iic r) :=
      fun z hz => (hd z (le_trans hz (min_le_right _ _))).continuousWithinAt
    have htail {v : ℕ → Spacing} (hv : Vanishing v) : map v atTop ≤ 𝓟 (Iic r) := by
      rw [le_principal_iff, mem_map]
      exact hv.eventually_le_const r.property
    exact (preconnected_spacing r).intermediate_value_Ioo
      (htail ha) (htail hb) hc (tendsto_map' hx) (tendsto_map' hy) ht
  choose c hc he using hit
  exact ⟨c, squeeze_zero (fun n => (c n).property.le)
    (fun n => le_trans (hc n) (min_le_left _ _)) ha, he⟩

/-- Countability forces all one-dimensional observations to agree in law.
Those projections determine the joint field law on the strong dual. -/
theorem cluster_subsingleton_of_countable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest}
    (hcompact : ∀ a : ℕ → Spacing, Vanishing a → ∃ (k : ℕ → ℕ) (μ : FieldLaw 2),
      StrictMono k ∧ Tendsto (fun j => law ν S (probeUnit ν S p) (a (k j))) atTop (𝓝 μ))
    (hcont : ∀ (f : SpinTest 2) (g : ℝ →ᵇ ℝ), ∀ᶠ a in (atBot : Filter Spacing),
      ContinuousAt (fun b => ∫ ω, g (ω f) ∂(law ν S (probeUnit ν S p) b).toMeasure) a)
    (hc : (clusterLaws ν S p).Countable) : (clusterLaws ν S p).Subsingleton := by
  intro μ hμ η hη
  apply OrderedPhase.fieldLaw_ext_of_map_eval
  intro f
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hev : Continuous (fun ω : Field 2 => ω f) := continuous_eval_const f
  rw [integral_map hev.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable,
    integral_map hev.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable]
  let G := g.compContinuous ⟨_, hev⟩
  let F (ρ : FieldLaw 2) := ∫ ω, G ω ∂ρ.toMeasure
  let u (d : Spacing) := F (law ν S (probeUnit ν S p) d)
  have hle {ρ ξ : FieldLaw 2} (hρ : ρ ∈ clusterLaws ν S p) (hξ : ξ ∈ clusterLaws ν S p) :
      F ξ ≤ F ρ := by
    apply Cardinal.Real.Ioo_countable_iff.mp
    apply (hc.image F).mono
    intro t ht
    obtain ⟨a, ha, ha'⟩ := hρ
    obtain ⟨b, hb, hb'⟩ := hξ
    obtain ⟨c, hcv, he⟩ := vanishing_of_intermediate (u := u) (hcont f g) ha hb
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ha' G)
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hb' G) ht
    obtain ⟨k, ζ, hk, hζ⟩ := hcompact c hcv
    refine ⟨ζ, ⟨c ∘ k, hcv.comp hk.tendsto_atTop, hζ⟩, ?_⟩
    exact tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hζ G)
      (tendsto_const_nhds.congr fun n => (he (k n)).symm)
  exact le_antisymm (hle hη hμ) (hle hμ hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling
