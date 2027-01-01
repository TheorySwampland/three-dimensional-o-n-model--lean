module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Reading

/-! The physical quarter test of a positive exterior source is the image of its single magnetic mode under a common real isometric embedding. Its complex Gram matrix is real. -/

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem on_core {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {A B : E →L[ℝ] D} (hu : u ∈ core s c)
    (he : ∀ (a : Test Q c) (ha : Far a), A (output s false ha) = B (output s false ha)) :
    A u = B u := by
  have hk : core s c ≤ (A-B).ker := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (A-B).isClosed_ker
    rintro _ ⟨⟨a,ha⟩,rfl⟩
    exact sub_eq_zero.mpr (he a ha)
  exact sub_eq_zero.mp (hk hu)

def test (d : Scalar.Law Q c Δ) (j : space Q →ₗᵢ[ℂ] H)
    (a : {a : Test Q c // Far a}) := j ((Disk.toDisk d.scales d.conformal d.plane one_pos) (Pose.turn d a.property).wave)

structure Embedding (s : Radial.System Q Δ) (d : Scalar.Law Q c Δ)
    (j : space Q →ₗᵢ[ℂ] H) where
  map : E →L[ℝ] H
  sample : ∀ (a : Test Q c) (ha : Far a),
    map (output s false ha) = j ((Disk.toDisk d.scales d.conformal d.plane one_pos) (Pose.turn d ha).wave)
  gram : ∀ u ∈ core s c, ∀ v ∈ core s c, ⟪map u,map v⟫_ℂ = (⟪u,v⟫_ℝ:ℂ)

theorem extend (d : Scalar.Law Q c Δ) (j : space Q →ₗᵢ[ℂ] H)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) : Nonempty (Embedding s d j) := by
  let X := samples s c
  let Y := test d j
  have hg (i l) : ⟪Y i,Y l⟫_ℂ = (⟪X i,X l⟫_ℝ:ℂ) := by
    change ⟪j ((Disk.toDisk d.scales d.conformal d.plane one_pos) (Pose.turn d i.property).wave),j ((Disk.toDisk d.scales d.conformal d.plane one_pos) (Pose.turn d l.property).wave)⟫_ℂ = _
    rw [j.inner_map_map,LinearIsometryEquiv.inner_map_map,← Port.first,← Port.first]
    exact Channel.gram s hν hS hp hQ d false false i.property l.property
  let : CompleteSpace (core s c) := (closed s c).completeSpace_coe
  let A : E →L[ℝ] H :=
    (Packet.linear (f := X) (S := core s c) rfl Y).comp (core s c).orthogonalProjectionOnto
  have he (a : Test Q c) (ha : Far a) :
      A (output s false ha) = j ((Disk.toDisk d.scales d.conformal d.plane one_pos) (Pose.turn d ha).wave) := by
    let p : core s c := ⟨_,single s ha⟩
    change Packet.linear (f := X) (S := core s c) rfl Y
      ((core s c).orthogonalProjectionOnto p.val) = _
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact Packet.single (V := Y) (f := X) (g := X) rfl (fun _ _ => rfl)
      (Channel.real_gram (u := Y) (v := X) hg) p ⟨a,ha⟩ rfl
  refine ⟨⟨A,he,fun u hu v hv => ?_⟩⟩
  have h₁ (a : Test Q c) (ha : Far a) (x : E) (hx : x ∈ core s c) :
      ⟪A (output s false ha),A x⟫_ℂ = (⟪output s false ha,x⟫_ℝ:ℂ) := by
    refine on_core s (A := ((innerSL ℂ (A (output s false ha))).restrictScalars ℝ).comp A)
      (B := Complex.ofRealCLM.comp (innerSL ℝ (output s false ha))) hx fun b hb => ?_
    change ⟪A (output s false ha),A (output s false hb)⟫_ℂ = _
    rw [he,he]
    exact hg ⟨a,ha⟩ ⟨b,hb⟩
  refine on_core s (A := ((innerSL ℂ (A u)).restrictScalars ℝ).comp A)
    (B := Complex.ofRealCLM.comp (innerSL ℝ u)) hv fun b hb => ?_
  change ⟪A u,A (output s false hb)⟫_ℂ = (⟪u,output s false hb⟫_ℝ:ℂ)
  rw [← inner_conj_symm,h₁ b hb u hu,Complex.conj_ofReal,real_inner_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
