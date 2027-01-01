module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Orthogonal

/-! The interior observation obtained from the reflected packet is the actual orthogonal image of the radial source vector. -/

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

def record (a : Test Q c) := Ward.packet s c (F a.f) (compact a.support)

theorem visible {A : Set (Point 2)} (a : Test Q c) (h : tsupport ⇑(F a.f) ⊆ A) :
    AEStronglyMeasurable[Recovery.Strong.Magnetic.info A] (record s a) (normalizedLaw Q).toMeasure := by
  have hm : Measurable[Recovery.Strong.Magnetic.info A] (Level.value (c / gain Q) (F a.f)) :=
    measurable_const.mul (Planar.Recovery.Strong.Magnetic.evaluate
      (component_compact 0 (compact a.support)) ((component_support _ _).trans h))
  exact (_root_.Real.continuous_exp.measurable.comp hm).stronglyMeasurable.aestronglyMeasurable.congr
    (Ward.packet_ae s c _ (compact a.support)).symm

theorem inside (d : Scalar.Law Q c Δ) (ha : Far a) :
    tsupport ⇑(F (radial d a).f) ⊆ Plane.chamber 0 unit := by
  intro x hx
  have hh : radius (τ x-0) < 1 := Channel.interior d false ha (support hx)
  change radius (x-0) < 1
  rwa [sub_zero,Channel.radius_mirror,← sub_zero x] at hh

def interior (d : Scalar.Law Q c Δ) (ha : Far a) : Radial.interior Q 0 unit :=
  ⟨record s (radial d a),(Plane.chamber_mem s ..).mpr (visible s _ (inside d ha))⟩

theorem turn (hw : Reconstructs (normalizedLaw Q) M W) (a : Test Q c) :
    Rigid.Special.Interior.turn s hw orthogonal (Channel.record s false a) = record s a := by
  have hm := motion_preserving 0 B₀ orthogonal s.regular hw
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hm).trans ?_
  refine (hm.quasiMeasurePreserving.ae_eq_comp (Ward.packet_ae s c a.f a.support)).trans ?_
  refine EventuallyEq.trans (.of_forall fun ω => ?_) (Ward.packet_ae s c _ (compact a.support)).symm
  refine congrArg _root_.Real.exp (congrArg (c / gain Q * ·) (congrArg ω (SchwartzMap.ext fun x => ?_)))
  change Stress.Shear.Net.Law.pull 0 (B₀).transpose _ (componentTest (N := 2) 0 a.f) x =
    componentTest (N := 2) 0 (F a.f) x
  rw [pull_apply,sub_zero,add_zero,componentTest_apply,componentTest_apply,reflected,value]

theorem read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (d : Scalar.Law Q c Δ) (ha : Far a) :
    Radial.inward s 0 unit (interior s d ha) = spatial G₀ Δ B₀ (output s false ha) := by
  obtain ⟨_,M,W,hw⟩ := Rigid.Special.Interior.records hν hS hp hQ
  rw [← Channel.common s d false ha,← Rigid.Special.Interior.read_turn s hw orthogonal,
    ← Rigid.Special.Interior.read_ball]
  exact congrArg (Rigid.Special.Interior.read s unit) (turn s hw (radial d a)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
