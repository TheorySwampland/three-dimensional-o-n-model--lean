module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Compact

/-! The selected returning radii carry whole shells to the positive
side of the origin. For a fixed outer shell its compactness makes
the inner estimate uniform in the outer point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Cloud (Stage)
open Lower (zone zone_norm zone_time compact_uniform)
open scoped Topology

variable (q : Cycle)

theorem zone_small {Δ : ℝ} {P : Point 2 → Prop} (hp : ∀ᶠ x in Pole.inward, P x) :
    ∀ᶠ r in (q.radial : Filter ℝ), ∀ x ∈ (zone Δ r).region, P x := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhdsWithin_iff.mp hp
  filter_upwards [q.radial_pos,q.radial_zero.eventually_lt_const (half_pos hε)] with r hr hs x hx
  change r < ε / 2 at hs
  refine he ⟨Metric.mem_ball.mpr ?_,?_⟩
  · rw [dist_zero_right]
    linarith only [hε,hs,(zone_norm hr hx).2]
  · exact lt_of_lt_of_le (by positivity) (zone_time hr hx).1

theorem zone_uniform {Δ s : ℝ} {f : Point 2 → Point 2 → ℝ}
    (hf : ∀ x ∈ (zone Δ s).region, Tendsto (fun p : Point 2 × Point 2 => f p.2 p.1)
      ((𝓝[≠] 0) ×ˢ 𝓝 x) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in (q.radial : Filter ℝ), ∀ x ∈ (zone Δ s).region, ∀ y ∈ (zone Δ r).region,
      |f x y| < ε := by
  have hk : IsCompact (zone Δ s).region := isCompact_closedBall _ _
  filter_upwards [zone_small q (Δ := Δ) (compact_uniform hk hf hε)] with r hr x hx y hy
  exact hr y hy x hx

theorem outer_stage : Tendsto (fun p : ℝ × ℝ × Stage => (p.1,p.2.2)) q.double q.phase := by
  intro s hs
  exact (mem_curry_iff.mp hs).mono fun _ ha => q.stage_limit.eventually ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
