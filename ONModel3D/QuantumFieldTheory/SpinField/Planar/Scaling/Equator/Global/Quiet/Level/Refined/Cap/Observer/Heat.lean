module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Sector

/-! The exterior measurements on two concentric observing disks agree after radial contraction, with the same physical placement in both slots. -/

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

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)
open Thermal.Dose.Transport.Physical (Heats radial)
variable {J : Conjugation H} {l : Flow (Motion H)} {p' : ℝ → H →L[ℂ] H}
    (g : Placement G j U d k) (hh : Heats J l p')
local notation "A₀" => radial J l p'


include g h hh in
theorem Normal.propagate (hx : Normal P W w hr x)
    (ht : t ∈ Ioc (0:ℝ) 1) (hA : Mode.Action d j ht (A₀ t)) (he : r = R * t) :
    Normal P W w hR (A₀ t x) := by
  refine ⟨Cone.invariant P g h ht hA hx.inside,fun b hb => ?_⟩
  have hrR : r ≤ R := he.le.trans (mul_le_of_le_one_right hR.le ht.2)
  have ha : Far (near d w hr b) :=
    (Port.far d w hr).mpr fun z hz => hrR.trans_lt ((Port.far d w hR).mp hb z hz)
  rw [hx.observe b ha,Mode.compare s h d false ht he ha hb,
    ← hh.radial_symmetric ht,P.scale h (Mode.single s hb) ht hA]

include g h hh in
theorem Normal.heat (hx : Normal P W w hr x) (hy : Normal P W w hR y)
    (ht : t ∈ Ioc (0:ℝ) 1) (hA : Mode.Action d j ht (A₀ t)) (he : r = R * t) :
    y = A₀ t x := hy.unique g (hx.propagate h g hh ht hA he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
