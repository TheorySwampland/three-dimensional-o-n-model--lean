module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Turn

/-! Pairing the polar image against one real quarter leg recovers the mixed radial Gram matrix with precisely one argument time reflected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time

open Critical Critical.Interaction Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace Real

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

local notation "τ" => ConstructiveQFT.Model.Ising3D.ScalingLimit.FieldMirror.reflect (coordinateFieldMirror 0)
local notation "F" => ConstructiveQFT.Model.Ising3D.ScalingLimit.FieldMirror.reflectTest (coordinateFieldMirror 0)
local notation "B₀" => Stress.reflection (QFTInfra.CFT.axis 0)

open Selection.Letter.Packet.Field
open Plane.Vertex (unit)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Recovery.Strong.Magnetic (info evaluate)
open Equator.Rigid (normalizedLaw)
open Stress.Geometry.Probe (component_compact component_support)
open Stress.Insertion.Radial (spatial)
open Channel (output)
open QFTInfra.Field.CorrelationFunction (JointDistribution)
open NonGaussian (betaChi)
open Stress.Shear.Net.Law (motion_preserving pull_apply)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    (s : Radial.System Q Δ)

local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)

theorem joint_record (a b : Test Q c) :
    Cayley.joint Q c Channel.product (F a.f) b.f =
      (⟪record s a,Channel.record s false b⟫_ℝ : ℂ) := by
  rw [L2.inner_def]
  have hp : MeasurePreserving (fun ω => gain Q • ω) Q.toMeasure
      (normalizedLaw Q).toMeasure := Sphere.scale_law Q (gain Q)
  have hu := L2.integrable_inner (𝕜 := ℝ) (record s a) (Channel.record s false b)
  let f (z : Field 2) := ⟪record s a z,Channel.record s false b z⟫_ℝ
  have hm : AEStronglyMeasurable f (Measure.map (fun z => gain Q • z) Q.toMeasure) := by
    rw [hp.map_eq]
    exact hu.aestronglyMeasurable
  have hi := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at hi
  change _ = ((∫ z, f z ∂(normalizedLaw Q).toMeasure : ℝ) : ℂ)
  rw [hi,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Ward.packet_pull s c _ (compact a.support),Ward.packet_pull s c _ b.support]
    with w h₁ h₂
  change _ = (⟪record s a (gain Q • w),Channel.record s false b (gain Q • w)⟫_ℝ : ℂ)
  change _ = (⟪Ward.packet s c _ (compact a.support) (gain Q • w),
    Ward.packet s c _ b.support (gain Q • w)⟫_ℝ : ℂ)
  rw [h₁,h₂,_root_.Real.inner_apply,Channel.product]

theorem gram (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (d : Scalar.Law Q c Δ) (ha : Far a) (hb : Far b) :
    ⟪(back d (Pose.turn d ha)).wave,(Pose.turn d hb).wave⟫_ℂ =
      (⟪spatial G₀ Δ B₀ (output s false ha),output s false hb⟫_ℝ : ℂ) := by
  rw [Channel.entry hν hS hp hQ,joint_back,joint_record s,← read s hν hS hp hQ d ha]
  exact congrArg Complex.ofReal (Radial.pairing s 0 unit (interior s d ha)
    (Channel.exterior s false hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
