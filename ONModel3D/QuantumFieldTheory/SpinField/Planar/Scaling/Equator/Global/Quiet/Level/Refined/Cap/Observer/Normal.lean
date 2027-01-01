module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Sector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Value

/-! The complex exterior reading determines a unique element of the physical magnetic sector. No boundedness in the whole physical space is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
local notation "T₀" => Disk.toDisk d.scales d.conformal d.plane one_pos

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open Scalar (generated generators Placement)
variable {s} {P : Mode.Embedding s d j} {G : Ground H} {U : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode}
local notation "K₀" => generated (generators j c)

local notation "C₀" => Mode.core s c
variable {x y z : H} {W : Test Q c → ℂ} {hr : 0 < r} {hR : 0 < R}


structure Normal (P : Mode.Embedding s d j) (W : Test Q c → ℂ)
    (w : ℂ) {r : ℝ} (hr : 0 < r) (x : H) : Prop where
  inside : x ∈ K₀
  observe : ∀ (a : Test Q c) (ha : Far (near d w hr a)),
    W a = ⟪x,P.map (output s false ha)⟫_ℂ

theorem normal (P : Mode.Embedding s d j) (hW : Pose.Reads d (near d w hr) W) :
    ∃ x, Normal P W w hr x := by
  obtain ⟨a,ha⟩ := hW
  let : CompleteSpace K₀ := (show IsClosed (K₀ : Set H) from isClosed_closure).completeSpace_coe
  refine ⟨_,(K₀).starProjection_apply_mem (j (T₀ a)),fun b hb => ?_⟩
  rw [Quest.tested (P.mem (Mode.single s hb)),P.sample,j.inner_map_map,
    LinearIsometryEquiv.inner_map_map]
  exact ha b hb

theorem Normal.unique (g : Placement G j U d k)
    (hx : Normal P W w hr x) (hy : Normal P W w hr y) : x = y := by
  refine P.characterize g hx.inside hy.inside fun u hu =>
    Mode.on_core s (A := ((innerSL ℂ x).restrictScalars ℝ).comp P.map)
      (B := ((innerSL ℂ y).restrictScalars ℝ).comp P.map) hu fun a ha => ?_
  obtain ⟨b,rfl⟩ := Port.onto d w hr a
  exact (hx.observe b ha).symm.trans (hy.observe b ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
