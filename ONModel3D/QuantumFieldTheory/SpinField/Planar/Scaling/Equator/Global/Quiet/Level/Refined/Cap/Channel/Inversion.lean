module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Isometry
import Mathlib.Tactic.FunProp
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local

/-! The magnetic Kelvin isometry interchanges the normalized radial packets and the corresponding polynomial windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open Selection.Letter.Packet.Field
open Plane.Vertex (Punctured offPole unit invertObservation inside outside)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Strong.Magnetic (info evaluate)
open Equator.Rigid (normalizedLaw)
open Stress.Multiple.Expansion.Window (kelvin_acts Block)
open Stress.Geometry.Probe (component_compact component_support)
open Stress.Shear.Net.Window (raw Atom)

variable (s : Radial.System Q Δ)

theorem visible {A : Set (Point 2)} (e : Bool) (a : Test Q c)
    (h : tsupport ⇑(shape e a.f) ⊆ A) :
    AEStronglyMeasurable[Recovery.Strong.Magnetic.info A] (record s e a) (normalizedLaw Q).toMeasure := by
  have hm : Measurable[Recovery.Strong.Magnetic.info A] (Level.value (c / gain Q) (shape e a.f)) :=
    measurable_const.mul (Planar.Recovery.Strong.Magnetic.evaluate (component_compact 0 (compact e a)) ((component_support _ _).trans h))
  exact (continuous_exp.measurable.comp hm).stronglyMeasurable.aestronglyMeasurable.congr
    (Ward.packet_ae s c _ (compact e a)).symm

def punctured (e : Bool) (a : Test Q c) : Punctured s :=
  ⟨record s e a,Annulus.region_ae s.regular
    (visible s e a (A := offPole) (fun _ hx => (good e a).nonzero hx))⟩

theorem invert (d : Scalar.Law Q c Δ) (e : Bool) (a : Test Q c) :
    invertObservation s (punctured s e a) = punctured s e (radial d a) := by
  let f := componentTest (N := 2) 0 (shape e a.f)
  let w : (Fin 1 → ℝ) → ℝ := fun v => Real.exp (c / gain Q * v 0)
  have hw : Measurable w := continuous_exp.measurable.comp
    (measurable_const.mul (measurable_pi_apply _))
  have h₀ : 0 ∉ tsupport ⇑f := fun h => (good e a).2 (component_support _ _ h)
  refine Plane.Vertex.invert_cylinder s (fun _ : Fin 1 => f)
    (fun _ => component_compact 0 (compact e a)) (fun _ => h₀) w hw _ _
    (Ward.packet_ae s c _ (compact e a)) ?_
  unfold f
  simp only [Disk.kelvin_component,radial_shape d]
  exact Ward.packet_ae s c _ (compact e (radial d a))

def word (a : Atom) : Punctured s :=
  ⟨raw s.regular.products a.val,
    Current.Lattice.Unique.raw_mem _ (Plane.Vertex.good_within ⟨_,a.property.1⟩)⟩

theorem word_inside (a : Atom) : (word s a).val = (inside s unit a).val := by
  change _ = raw s.regular.products (a.val.place Δ unit 0)
  rw [show a.val.place Δ unit 0 = a.val from Block.place_id _ _]
  rfl

theorem word_outside (a : Atom) :
    (invertObservation s (word s a)).val = (outside s unit a).val := by
  rw [Plane.Vertex.invertObservation_word s _ a.property.1 rfl]
  change _ = raw s.regular.products ((a.val.invert Δ).place Δ unit 0)
  rw [show (a.val.invert Δ).place Δ unit 0 = _ from Block.place_id (a.val.invert Δ) _]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end
