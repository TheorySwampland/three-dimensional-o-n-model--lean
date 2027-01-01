module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-! A quarter action checked on the exterior generators intertwines the radial contractions throughout the magnetic sector. Thus a magnetic energy vector is also a physical radial energy vector. -/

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

open Stress.Shear.Net
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open Scalar (generated generators Placement)
variable {s} (P : Embedding s d j)
local notation "K₀" => generated (generators j c)

open Stress.Insertion.Radial (Eigen)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
variable {m : ℝ}

def Action (d : Scalar.Law Q c Δ) (j : space Q →ₗᵢ[ℂ] H) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) 1) (A : H →L[ℂ] H) : Prop :=
  ∀ (a : Test Q c) (ha : Far a),
    A (j ((Disk.toDisk d.scales d.conformal d.plane one_pos) (Pose.turn d ha).wave)) = j ((Disk.toDisk d.scales d.conformal d.plane one_pos) (Pose.turn d (Cayley.farther d ha ht)).wave)

include h

theorem Embedding.scale (hu : u ∈ core s c) (ht : t ∈ Ioc (0:ℝ) 1)
    {A : H →L[ℂ] H} (hA : Action d j ht A) : A (P.map u) = P.map (fₜ t u) := by
  refine on_core s (A := (A.restrictScalars ℝ).comp P.map) (B := P.map.comp (fₜ t)) hu ?_
  intro a ha
  change A (P.map (output s false ha)) = P.map (fₜ t (output s false ha))
  rw [← farther s h d false ha ht,P.sample,P.sample,hA a ha]

theorem Embedding.eigen (hu : u ∈ core s c) (he : Eigen G₀ Δ m u)
    (ht : t ∈ Ioc (0:ℝ) 1) {A : H →L[ℂ] H} (hA : Action d j ht A) :
    A (P.map u) = t^m • P.map u := by
  rw [P.scale h hu ht hA,he t ht,map_smul]

theorem Embedding.unit_eigen (hu : u ∈ core s c) (he : Eigen G₀ Δ m u)
    (ht : exp (-1) ∈ Ioc (0:ℝ) 1) {A : H →L[ℂ] H} (hA : Action d j ht A) :
    A (P.map u) = exp (-m) • P.map u := by
  rw [P.eigen h hu he ht hA,← Real.exp_mul,neg_one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
