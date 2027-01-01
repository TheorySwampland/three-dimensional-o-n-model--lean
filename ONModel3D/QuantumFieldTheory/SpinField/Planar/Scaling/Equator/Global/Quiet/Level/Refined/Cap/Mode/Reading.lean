module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Diagonal

/-! A magnetic vacuum row has a unique normalized representative at each enclosing disk. These representatives satisfy the exact radial heat equation. -/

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

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {W : Test Q c → ℂ} {hr : 0 < r} {hR : 0 < R}

structure Reads (s : Radial.System Q Δ) (d : Scalar.Law Q c Δ) (W : Test Q c → ℂ)
    (w : ℂ) {r : ℝ} (hr : 0 < r) (u : E) : Prop where
  inside : u ∈ core s c
  observe : ∀ (a : Test Q c) (ha : Far (near d w hr a)),
    (W a).re = ⟪u,output s false ha⟫_ℝ

theorem exists_reads (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hW : Pose.Reads d (near d w hr) W) : ∃ u, Reads s d W w hr u := by
  obtain ⟨z,hz⟩ := hW
  obtain ⟨v,hv⟩ := Channel.extract s hν hS hp hQ d z
  obtain ⟨u,hu,he⟩ := project s c v
  refine ⟨u,hu,fun a ha => ?_⟩
  rw [hz a ha,← Port.first d ha,hv,he]

variable {s} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}

theorem Reads.unique (hu : Reads s d W w hr u) (hv : Reads s d W w hr v) : u = v := by
  refine read s hu.inside hv.inside fun a ha => ?_
  obtain ⟨b,rfl⟩ := Port.onto d w hr a
  exact (hu.observe b ha).symm.trans (hv.observe b ha)

include h in
theorem Reads.propagate (hu : Reads s d W w hr u)
    (ht : t ∈ Ioc (0:ℝ) 1) (he : r = R * t) :
    Reads s d W w hR (fₜ t u) := by
  refine ⟨stable s h d ht hu.inside,fun a ha => ?_⟩
  have hrR : r ≤ R := he.le.trans (mul_le_of_le_one_right hR.le ht.2)
  have hb : Far (near d w hr a) :=
    (Port.far d w hr).mpr fun x hx => hrR.trans_lt ((Port.far d w hR).mp ha x hx)
  rw [hu.observe a hb,compare s h d false ht he hb ha,
    flow_symm s.geometry.conformal s.geometry.bounded (show UnitRadius t from ht)]

include h in
theorem Reads.heat (hu : Reads s d W w hr u) (hv : Reads s d W w hR v)
    (ht : t ∈ Ioc (0:ℝ) 1) (he : r = R * t) : v = fₜ t u :=
  hv.unique (hu.propagate h ht he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
