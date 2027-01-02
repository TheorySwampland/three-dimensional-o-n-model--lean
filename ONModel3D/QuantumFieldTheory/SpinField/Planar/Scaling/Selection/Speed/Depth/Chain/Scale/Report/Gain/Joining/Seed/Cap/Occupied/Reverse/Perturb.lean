module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Limit

/-! Translate the second input by a single vanishing displacement. Both the physical and projected legs vary continuously along it, and the reflected input avoids the exceptional pole eventually. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse

open Network Network.Flow Network.Flow.Mark Spherical Filter
open QFTInfra.Foundation (Point)
open Lens (View pole pole_norm)
open Atlas (north north_norm openDomain)
open UniqueCFT.Kelvin (inv inv_smooth)
open scoped Classical Topology

variable {κ α : Type} {F : Frame κ} {c : Point 2} {r : ℝ}
    {x : Leg} {a : Filter α} {f : α → Leg} {z w : Atlas.Space}

def translate (x : Leg) (t : Point 2) : Leg := (x.1+t,x.2)

theorem shifted (x : Leg) : Follows (𝓝[≠] (0 : Point 2)) (translate x) x :=
  ⟨Mixed.Magnetic.translated x.1,tendsto_const_nhds,fun _ => rfl⟩

theorem Follows.chart (h : Follows a f x) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hd : x.1 ∈ openDomain z w) :
    Follows a (fun t => Mixed.leg z w (f t)) (Mixed.leg z w x) := by
  have hu := (Atlas.change_smooth hz hw hd).continuousAt.tendsto.comp h.center
  refine ⟨hu,?_,h.color⟩
  have hi := Atlas.unit_smooth.continuous
  exact (((hi.tendsto _).comp h.center).div ((hi.tendsto _).comp hu)
    (Atlas.unit_pos _).ne').mul h.unit

theorem Follows.place (h : Follows a f x) (q : Sphere) :
    Follows a (fun t => placeLeg q (f t)) (placeLeg q x) :=
  ⟨tendsto_const_nhds.add (tendsto_const_nhds.smul h.center),
    tendsto_const_nhds.mul h.unit,h.color⟩

theorem Follows.output (h : Follows a f x) (v : View F c r)
    (hz : ‖z‖ = 1) (he : z 3 = 0) (hx : Outside c r x) (b : Bool) :
    Follows a (fun t => Reverse.output v z b (f t)) (Reverse.output v z b x) :=
  ((h.chart north_norm v.norm_axis (hx.axis v)).place v.pose).chart (pole_norm b) hz
    (hx.domain v he b)

def opposite (c : Point 2) (r : ℝ) (x : Leg) : Leg :=
  (reflected c r x.1,
    if h : 0 < dilation c r x.1 then ⟨dilation c r x.1 * x.2.1.val,mul_pos h x.2.1.property⟩
    else x.2.1,x.2.2)

theorem reflected_leg (hr : 0 < r) (hx : x.1 ≠ c) :
    Reflected c r x (opposite c r x) := by
  refine ⟨rfl,?_,rfl⟩
  simp only [opposite,dite_eq_left (dilation_pos hr hx)]

theorem Follows.opposite (h : Follows a f x) (hr : 0 < r) (hx : x.1 ≠ c) :
    Follows a (fun t => Reverse.opposite c r (f t)) (Reverse.opposite c r x) := by
  have he := h.center.sub (tendsto_const_nhds (x := c))
  have hd := sub_ne_zero.mpr hx
  have hp := Stress.Geometry.radius_pos hd
  have hv := (inv_smooth hd).continuousAt.tendsto.comp he
  refine ⟨(tendsto_const_nhds.smul hv).add tendsto_const_nhds,?_,h.color⟩
  rw [(reflected_leg hr hx).unit]
  have ha := (Stress.Geometry.continuous_radius.tendsto _).comp he
  have hu : Tendsto (fun t => dilation c r (f t).1) a (𝓝 (dilation c r x.1)) :=
    tendsto_const_nhds.div (ha.pow 2) (pow_pos hp 2).ne'
  refine (hu.mul h.unit).congr' ?_
  filter_upwards [h.center.eventually_ne hx] with t ht
  exact (reflected_leg hr ht).unit.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse
end
