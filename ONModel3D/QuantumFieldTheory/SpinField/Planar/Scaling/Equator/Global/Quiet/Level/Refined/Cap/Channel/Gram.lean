module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Inversion
import Mathlib.Tactic.Linarith

/-! The full Gram matrix agrees with radial reflection positivity. This includes the mixed matrix entries of the first leg and the diagonal source. -/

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

open NonGaussian (betaChi)
open Plane.Vertex (atom read_inside read_outside)
open Stress.Geometry (interaction_radius)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem remote (e : Bool) (ha : Far a) :
    tsupport ⇑(shape e a.f) ⊆ Plane.remote 0 unit := by
  intro x hx
  change 1 < radius (x-0)
  rw [sub_zero]
  have he {y : Point 2} (hy : y ∈ tsupport ⇑a.f) : 1 < radius y := by
    have h : 1 < radius y ^ 2 := ha y hy
    by_contra! h'
    exact h.not_ge (by simpa using pow_le_pow_left₀ (show 0 ≤ radius y from sqrt_nonneg _) h' 2)
  rcases side e hx with h|h
  · exact he h
  rw [← radius_mirror]
  exact he h

theorem interior (d : Scalar.Law Q c Δ) (e : Bool) (ha : Far a) :
    tsupport ⇑(shape e (radial d a).f) ⊆ Plane.chamber 0 unit := by
  rw [← radial_shape d]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (kelvin_acts Δ).support (good e a) hx
  have h : 1 < radius (y-0) := remote e ha hy
  rw [sub_zero] at h
  change radius (QFTInfra.CFT.inversion y-0) < 1
  rw [sub_zero,interaction_radius,Stress.Insertion.Radial.inv_radius ((good e a).nonzero hy)]
  exact inv_lt_one_of_one_lt₀ h

def exterior (e : Bool) (ha : Far a) : Radial.exterior s 0 unit :=
  ⟨record s e a,Ward.packet_outside s c _ _ (remote e ha)⟩

def interiorRecord (d : Scalar.Law Q c Δ) (e : Bool) (ha : Far a) : Radial.interior Q 0 unit :=
  ⟨record s e (radial d a),(Plane.chamber_mem s ..).mpr
    (visible s e _ (interior d e ha))⟩

def output (e : Bool) (ha : Far a) :=
  Radial.outward s 0 unit (exterior s e ha)

theorem common (d : Scalar.Law Q c Δ) (e : Bool) (ha : Far a) :
    Radial.inward s 0 unit (interiorRecord s d e ha) = output s e ha := by
  apply Plane.Vertex.ext s
  intro w
  rw [output,← read_outside s unit w,← Radial.pairing]
  have hr : ⟪(interiorRecord s d e ha).val,(outside s unit w).val⟫_ℝ =
      ⟪(exterior s e ha).val,(inside s unit w).val⟫_ℝ := by
    rw [← word_outside,← word_inside]
    change ⟪punctured s e (radial d a),invertObservation s (word s w)⟫_ℝ =
      ⟪punctured s e a,word s w⟫_ℝ
    rw [← invert s d,(invertObservation s).inner_map_map]
  rw [hr,real_inner_comm,Radial.pairing,read_inside,
    read_outside,real_inner_comm]

theorem gram (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (d : Scalar.Law Q c Δ) (e h : Bool)
    (ha : Far a) (hb : Far b) :
    ⟪(turn d e ha).wave,(turn d h hb).wave⟫_ℂ = (⟪output s e ha,output s h hb⟫_ℝ : ℂ) := by
  rw [entry hν hS hp hQ,joint_turn,joint_record s,← common s d e ha]
  exact congrArg Complex.ofReal (Radial.pairing s 0 unit (interiorRecord s d e ha)
    (exterior s h hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Channel
end
