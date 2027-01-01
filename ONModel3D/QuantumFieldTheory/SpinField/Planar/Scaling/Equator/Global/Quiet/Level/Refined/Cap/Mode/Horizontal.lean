module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Primary

/-! An actual self-adjoint vacuum row has the same primary coefficient after translation to any disk inside the unit disk, with only the dilation factor remaining. -/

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

open Plane.Vertex (unit affine preserving place realize)
open Rigid.Special.Interior (shift shift_ball)
open Annulus.Symmetry.Physical.Translation (radius_le exists_extension dense test_pair)
open Stress.Insertion.Radial (Eigen Lowest)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
variable {m : ℝ} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    {l : Spacing}

attribute [local instance] InnerProductSpace.complexToReal
open ContinuousLinearMap (adjoint_inner_left)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {x y : H} {s} (P : Embedding s d j)

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion)
open Scalar (Placement)
variable [CompleteSpace H] {G : Ground H} {U V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode}
local notation "D₁" => planeNet G.net (ball 0 1)
variable (g : Placement G j U d k) (hg : Cross.Full g.half)
    (hk : Pose.UnitPolar G j c)
    (u₁ : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (u₂ : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)

include g hg hk

theorem Embedding.leg (X : Row.self D₁) (ha : Far a) :
    ⟪Row.quarter u₁ u₂ X,P.map (output s false ha)⟫_ℂ =
      ⟪X.val G.vacuum,j a.wave⟫_ℂ := by
  rw [P.sample]
  have hl := (Pose.unit g hg hk u₁ u₂ ha).leg X.val X.property.1
  rw [← adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,X.property.2] at hl
  exact hl

theorem Embedding.transfer (hw : l.val + ‖w‖ ≤ 1) (X Y : Row.self D₁)
    (hv : ∀ a : Test Q c, V (j (near d w l.property a).wave) = j a.wave)
    (hxy : V (X.val G.vacuum) = Y.val G.vacuum) :
    Transfer P hw (Row.quarter u₁ u₂ X) (Row.quarter u₁ u₂ Y) := by
  intro a ha
  rw [P.leg g hg hk u₁ u₂,P.leg g hg hk u₁ u₂,← hxy,← hv a,V.inner_map_map]

include h in
theorem Embedding.horizontal (hw : l.val + ‖w‖ ≤ 1) (X Y : Row.self D₁)
    (hv : ∀ a : Test Q c, V (j (near d w l.property a).wave) = j a.wave)
    (hxy : V (X.val G.vacuum) = Y.val G.vacuum) (hz : v ∈ core s c)
    (hl : Lowest v) (he : Eigen G₀ Δ m v) :
    ⟪P.map v,Row.quarter u₁ u₂ Y⟫_ℂ = l.val^m • ⟪P.map v,Row.quarter u₁ u₂ X⟫_ℂ :=
  P.primary h (P.transfer g hg hk u₁ u₂ hw X Y hv hxy) hz hl he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mode
end
