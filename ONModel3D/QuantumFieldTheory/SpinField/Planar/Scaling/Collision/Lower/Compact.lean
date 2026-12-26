module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Filter

/-! A joint limit near every point of a compact region gives one
threshold for all points in that region. In the application the outer
window stays fixed while the inner window approaches the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open scoped Topology

theorem compact_uniform_at {ι : Type*} {L : Filter ι} {K : Set (Point 2)} (hk : IsCompact K)
    {f : Point 2 → ι → ℝ}
    (hf : ∀ x ∈ K, Tendsto (fun p : ι × Point 2 => f p.2 p.1)
      (L ×ˢ 𝓝 x) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in L, ∀ x ∈ K, |f x y| < ε := by
  have he : ∀ᶠ p : ι × Point 2 in L ×ˢ 𝓝ˢ K, |f p.2 p.1| < ε := by
    refine hk.mem_prod_nhdsSet_of_forall fun x hx => ?_
    have ht := Metric.tendsto_nhds.mp (hf x hx) ε hε
    simp only [Real.dist_eq, sub_zero] at ht
    exact ht
  exact he.curry.mono fun _ hy => hy.self_of_nhdsSet

theorem compact_uniform {K : Set (Point 2)} (hk : IsCompact K)
    {f : Point 2 → Point 2 → ℝ}
    (hf : ∀ x ∈ K, Tendsto (fun p : Point 2 × Point 2 => f p.2 p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in Pole.inward, ∀ x ∈ K, |f x y| < ε :=
  (compact_uniform_at hk hf hε).filter_mono Pole.inward_le

theorem zone_uniform {Δ s : ℝ} {f : Point 2 → Point 2 → ℝ}
    (hf : ∀ x ∈ (zone Δ s).region, Tendsto (fun p : Point 2 × Point 2 => f p.2 p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in (radial : Filter ℝ), ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region,
      |f x y| < ε := by
  have hk : IsCompact (zone Δ s).region := isCompact_closedBall _ _
  filter_upwards [zone_small (Δ := Δ) (compact_uniform hk hf hε)] with r hr x hx y hy
  exact hr y hy x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
