module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Nested

/-! Changing concentric observers is precisely radial heat flow, first on individual exterior tests and then on their closed real span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r t : ℝ} {w : ℂ} {a : Test Q c} {d : Scalar.Law Q c Δ}
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (output record)
open Cayley (Far)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Plane.Vertex (Joint chart chart_outer chart_inside chart_inward)
variable (s : Radial.System Q Δ) (h : Joint Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "fₜ" => flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

include h

theorem compare (d : Scalar.Law Q c Δ) (e : Bool)
    {hr : 0 < r} {hR : 0 < R} (ht : t ∈ Ioc (0:ℝ) 1) (he : r = R * t)
    (ha : Far (near d w hr a)) (hb : Far (near d w hR a)) :
    output s e ha = fₜ t (output s e hb) := by
  refine ext_inner_left ℝ fun v => ?_
  let z := planeLift w
  let u : Radial.interior Q z ⟨r,hr⟩ := ⟨_,chart_inside s z ⟨r,hr⟩ h v⟩
  have hy := Radial.crossed s z (t := ⟨t,ht.1⟩) (r := ⟨r,hr⟩) (R := ⟨R,hR⟩)
    he ht.2 u (Port.observer s d e hb)
  rw [← Port.placed_read s d e ha,← Port.placed_read s d e hb,
    ← chart_outer s z ⟨r,hr⟩ h v,
    ← flow_symm s.geometry.conformal s.geometry.bounded (show UnitRadius t from ht)]
  have hu : Radial.inward s z ⟨r,hr⟩ u = v := chart_inward s z ⟨r,hr⟩ h v
  rw [hu] at hy
  exact hy

omit h in
theorem near_resize (d : Scalar.Law Q c Δ) (b : Test Q c) (ht : 0 < t) :
    (near d 0 one_pos b).resize d.scales ht = near d 0 ht b := by
  exact (Cayley.resize_twice d (b.offset d.conformal 0) one_pos ht).trans
    (congrArg (fun x : Spacing => (b.offset d.conformal 0).resize d.scales x.property)
      (show (⟨1*t,mul_pos one_pos ht⟩ : Spacing) = ⟨t,ht⟩ from Subtype.ext (one_mul t)))

omit h in
theorem identify (e : Bool) {a b : Test Q c} (ha : Far a) (hb : Far b) (he : a = b) :
    output s e ha = output s e hb := by
  subst b
  rfl

theorem farther (d : Scalar.Law Q c Δ) (e : Bool)
    (ha : Far a) (ht : t ∈ Ioc (0:ℝ) 1) :
    output s e (Cayley.farther d ha ht) = fₜ t (output s e ha) := by
  obtain ⟨b,rfl⟩ := Port.onto d 0 one_pos a
  have he := near_resize d b ht.1
  have hg : Far (near d 0 ht.1 b) := he ▸ Cayley.farther d ha ht
  exact (identify s e (Cayley.farther d ha ht) hg he).trans
    (compare s h d e ht (one_mul t).symm hg ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
