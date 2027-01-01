module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Normal

/-! The two real radial vectors associated to a physical insertion are obtained by orthogonal projection onto the monochromatic subspace. -/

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


open ContinuousLinearMap (adjoint_inner_left)
variable (P)

def realPart : H →L[ℝ] E :=
  let : CompleteSpace C₀ := (Mode.closed s c).completeSpace_coe
  (C₀).starProjection.comp P.map.adjoint

def imagPart (x : H) : E := realPart P ((-Complex.I) • x)

theorem realPart_mem (x : H) : realPart P x ∈ C₀ := by
  let : CompleteSpace C₀ := (Mode.closed s c).completeSpace_coe
  exact (C₀).starProjection_apply_mem _

theorem imagPart_mem (x : H) : imagPart P x ∈ C₀ := realPart_mem P _

theorem realPart_pair (x : H) (hv : v ∈ C₀) :
    ⟪realPart P x,v⟫_ℝ = (⟪x,P.map v⟫_ℂ).re := by
  let : CompleteSpace C₀ := (Mode.closed s c).completeSpace_coe
  have he : ⟪v,P.map.adjoint x - realPart P x⟫_ℝ = 0 :=
    (C₀).sub_starProjection_mem_orthogonal (P.map.adjoint x) _ hv
  rw [real_inner_comm,inner_sub_left,adjoint_inner_left,real_inner_eq_re_inner ℂ] at he
  exact (sub_eq_zero.mp he).symm

theorem real_read (x : H) (hv : v ∈ C₀) :
    ⟪realPart P x,v⟫_ℝ = (⟪P.map v,x⟫_ℂ).re := by
  rw [realPart_pair P x hv,← inner_conj_symm (P.map v) x,Complex.conj_re]

theorem imag_read (x : H) (hv : v ∈ C₀) :
    ⟪imagPart P x,v⟫_ℝ = (⟪P.map v,x⟫_ℂ).im := by
  rw [imagPart,real_read P _ hv,inner_smul_right]
  simp

variable {P}

theorem Normal.real (hx : Normal P W w hr x) :
    Mode.Reads s d W w hr (realPart P x) := by
  refine ⟨realPart_mem P x,fun b hb => ?_⟩
  rw [realPart_pair P x (Mode.single s hb),hx.observe b hb]

theorem Normal.read (hx : Normal P W w hr x) (hu : Mode.Reads s d W w hr u)
    (hv : v ∈ C₀) : ⟪u,v⟫_ℝ = (⟪P.map v,x⟫_ℂ).re := by
  rw [hu.unique hx.real,real_read P _ hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
