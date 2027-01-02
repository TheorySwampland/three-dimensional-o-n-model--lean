module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Perturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Pair

/-! A single small translation works simultaneously for all letters. It removes the missing point on the reflected side, while leaving both copies strictly exterior in their original coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Network.Flow.Mark Spherical Filter
open QFTInfra.Foundation (Point)
open Lens (View pole pole_norm)
open Atlas (north north_norm openDomain)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {c : Point 2} {r : ℝ}
    {x : Leg} {z : Atlas.Space}

local notation "a₀" => 𝓝[≠] (0 : Point 2)

theorem Outside.eventually (hx : Outside c r x) :
    ∀ᶠ t in a₀, Outside c r (translate x t) := by
  have he := (shifted x).center.sub (tendsto_const_nhds (x := c))
  exact ((Stress.Geometry.continuous_radius.tendsto _).comp he).eventually (lt_mem_nhds hx)

theorem Outside.escapes (hx : Outside c r x) (v : View F c r) :
    ∀ᶠ t in a₀, (opposite c r (translate x t)).1 ≠ v.pole := by
  by_cases he : (opposite c r x).1 = v.pole
  · filter_upwards [self_mem_nhdsWithin] with t ht
    intro h
    have hh := reflected_injective c v.pos (h.trans he.symm)
    exact ht (add_eq_left.mp hh)
  exact ((shifted x).opposite v.pos (hx.ne v.pos)).center.eventually_ne he

theorem image_domain (v : View F c r) (he : z 3 = 0) (hx : Outside c r x)
    (hb : (opposite c r x).1 ≠ v.pole) :
    (side v (opposite c r x)).1 ∈ openDomain north z := by
  rw [side_reflected v (hx.ne v.pos) (hx.avoid v) hb (reflected_leg v.pos (hx.ne v.pos))]
  have hd : (side v x).1 ∈ openDomain (-north) north := by
    rw [center]
    exact domain (normalize_ne v (hx.ne v.pos) (hx.avoid v) hb)
  intro h
  change Atlas.chart north (Atlas.change (-north) north (side v x).1) = -z at h
  rw [Atlas.chart_change south north_norm hd] at h
  exact hx.domain v he false h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
