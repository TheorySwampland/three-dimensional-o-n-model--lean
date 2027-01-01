module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System

/-! Every orthogonal change of coordinates that carries one positive test to another acts on the radial single insertion by the corresponding spatial isometry. -/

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

open Stress.Insertion.Radial (spatial planeFrame)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
variable {B : Stress.Tensor} {b : Test Q c} {θ : ℝ}

open Stress.Shear.Net.Law (motion_preserving pull_apply transpose_orthogonal)
open Stress.Geometry (interaction_radius radius_mulVec)
open Equator.Rigid (normalizedLaw)
open QFTInfra.Field.CorrelationFunction (JointDistribution)
open Plane.Vertex (unit)
open Rigid.Special.Interior (read_turn read_ball)

variable {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

theorem height (hB : B.transpose * B = 1) (x : Point 2) :
    Cayley.height (B.mulVec x) = Cayley.height x := by
  rw [Cayley.height,Cayley.height,interaction_radius,radius_mulVec hB,interaction_radius]

theorem radial_turn (d : Scalar.Law Q c Δ) (hB : B.transpose * B = 1)
    (he : ∀ x, b.f x = a.f (B.transpose.mulVec x)) (x : Point 2) :
    (Cayley.radial d b).f x = (Cayley.radial d a).f (B.transpose.mulVec x) := by
  rw [Cayley.radial_value,Cayley.radial_value,Cayley.inverse,Cayley.inverse,
    height (transpose_orthogonal B hB),he,Matrix.mulVec_smul]

theorem record_turn (hw : Reconstructs (normalizedLaw Q) M W) (hB : B.transpose * B = 1)
    (he : ∀ x, b.f x = a.f (B.transpose.mulVec x)) :
    Rigid.Special.Interior.turn s hw hB (record s false a) = record s false b := by
  have hm := motion_preserving 0 B hB s.regular hw
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ hm).trans ?_
  refine (hm.quasiMeasurePreserving.ae_eq_comp (Ward.packet_ae s c a.f a.support)).trans ?_
  refine EventuallyEq.trans (.of_forall fun ω => ?_) (Ward.packet_ae s c b.f b.support).symm
  refine congrArg exp (congrArg (c / gain Q * ·) (congrArg ω (SchwartzMap.ext fun x => ?_)))
  change Stress.Shear.Net.Law.pull 0 B.transpose _ (componentTest (N := 2) 0 a.f) x =
    componentTest (N := 2) 0 b.f x
  rw [pull_apply,sub_zero,add_zero,componentTest_apply,componentTest_apply,he]

include hν hS hp hQ in
theorem orthogonal (d : Scalar.Law Q c Δ) (hB : B.transpose * B = 1)
    (ha : Far a) (hb : Far b) (he : ∀ x, b.f x = a.f (B.transpose.mulVec x)) :
    output s false hb = spatial G₀ Δ B (output s false ha) := by
  obtain ⟨_,M,W,hw⟩ := Rigid.Special.Interior.records hν hS hp hQ
  rw [← Channel.common s d false ha,← Channel.common s d false hb,← Rigid.Special.Interior.read_turn s hw hB,
    ← Rigid.Special.Interior.read_ball]
  exact congrArg (Rigid.Special.Interior.read s Plane.Vertex.unit) (record_turn s hw hB (radial_turn d hB he)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
