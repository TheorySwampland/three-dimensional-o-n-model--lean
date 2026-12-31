module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Form
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! An entire square-integrable continuous readout belongs to the compact-window subspace. Inversion sends it to the matching exterior subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match

open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Recovery.Strong.Magnetic (info evaluate)
open Stress.Geometry (radius_smul interaction_radius)
open Stress.Geometry.Probe (component_compact component_support)
open Stress.Multiple.Expansion.Window (kelvin_acts)
open QFTInfra.CFT

variable {G : Reference.Source} {X Y : Sphere.Row}


theorem mem (h : X.square Q) : MemLp X.apply 2 Q.toMeasure :=
  (memLp_two_iff_integrable_sq X.continuous_apply.aestronglyMeasurable).mpr h

def record (h : X.square Q) : Ambient Q := (mem h).toLp _

theorem record_ae (h : X.square Q) : record h =ᵐ[Q.toMeasure] X.apply :=
  (mem h).coeFn_toLp

theorem record_pair (hx : X.square Q) (hy : Y.square Q) :
    ⟪record hx,record hy⟫ = Sphere.Row.pair Q X Y := inner_ae (record_ae hx) (record_ae hy)

theorem record_norm (hx : X.square Q) : ‖record hx‖^2 = Sphere.Row.pair Q X X := by
  rw [← real_inner_self_eq_norm_sq,record_pair]

theorem local_record {U : Set (Point 2)} (hx : X.compact)
    (hf : ∀ i, tsupport ⇑(X.test i) ⊆ U) : Measurable[info U] X.apply := by
  let _ : MeasurableSpace (Field 2) := info U
  exact X.continuous.measurable.comp (Measurable.of_eval fun i =>
    evaluate (component_compact (X.color i) (hx i))
      ((component_support (X.color i) _).trans (hf i)))

theorem inside (hg : Reference.Generates G Q) (hx : X.inside) (r : Spacing)
    (h : (X.shrink Δ r).square Q) : record h ∈ Inner Q 0 r := by
  let U := {x : Point 2 | Interaction.radius x < r.val}
  refine region_le (products hg) (U := U) 0 r (fun _ hy => by rw [sub_zero]; exact hy)
    (support_lp hg (mem h) (local_record (hx.good.compact.move Δ r 0) ?_))
  intro i y hy
  obtain ⟨z,hz,rfl⟩ := Sphere.scale_support Δ r (hx i).1.1 hy
  change Interaction.radius (r.val • z) < r.val
  rw [interaction_radius,radius_smul r.property.le,← interaction_radius]
  exact (mul_lt_iff_lt_one_right r.property).mpr ((hx i).2 _ hz)

theorem inside_unit (hg : Reference.Generates G Q) (hx : X.inside) (h : X.square Q) :
    record h ∈ Inner Q 0 Sphere.unit :=
  region_le (products hg) (U := {x | Interaction.radius x < 1}) 0 Sphere.unit
    (fun _ hy => by rw [sub_zero]; exact hy)
    (support_lp hg (mem h) (local_record hx.good.compact fun i _ hy => (hx i).2 _ hy))

theorem outside (s : Data Q K Δ) (hg : Reference.Generates G Q) (hx : X.inside)
    (h : (X.invert Δ).square Q) : record h ∈ Outer s 0 Sphere.unit := by
  let U := {x : Point 2 | 1 < Interaction.radius x}
  refine Current.Lattice.Unique.regionSpace_le_outer s.products Δ (U := U) 0 Sphere.unit
    (fun _ hy => by rw [sub_zero]; exact hy)
    (support_lp hg (mem h) (local_record (hx.good.invert Δ).compact ?_))
  intro i z hz
  obtain ⟨v,hv,rfl⟩ := (kelvin_acts Δ).support (hx i).1 hz
  have hn := (hx i).1.nonzero hv
  change 1 < Interaction.radius (inversion v)
  rw [interaction_radius,Insertion.Radial.inv_radius hn,← interaction_radius]
  exact (one_lt_inv₀ (Collision.radius_pos hn)).mpr ((hx i).2 _ hv)

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
