module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Space

/-! A real linear functional on magnetic radial vectors obtained by
taking the quarter power of a local self-adjoint vacuum row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Critical Critical.Interaction Filter Set MeasureTheory
open Planar.Recovery.Plane (space)
open NonGaussian (betaChi)
open Scalar (Test)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Channel (output)
open Cayley (Far)
open Stress.Insertion.Radial (flow turn)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ r t m : ℝ} {d : Scalar.Law Q c Δ} {b : Test Q c}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {s : Radial.System Q Δ} {U : Set ℝ}

local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "fₜ" => flow K₀ Δ

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground boostAt boostAt_eq)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {G : Ground H} {V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {x : H}
    {M : VonNeumannAlgebra H} {Ω : H}

local notation "B" => planeNet G.net (ball 0 1)

def read (P : Mode.Embedding s d j) (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (X : Row.self M) : E →L[ℝ] ℂ :=
  ((innerSL ℂ (Row.quarter u v X)).restrictScalars ℝ).comp P.map

theorem read_bound (P : Mode.Embedding s d j) (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (X : Row.self M) : ‖read P u v X‖ ≤ ‖X.val Ω‖ * ‖P.map‖ := by
  have hu : ‖Row.quarter u v X‖ ≤ ‖X.val Ω‖ := by
    have he := Quarter.test_norm u v X.property.1
    rw [X.property.2,← sq] at he
    exact le_of_sq_le_sq he (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg (X.val Ω)) (norm_nonneg P.map))
    fun y => ?_
  rw [mul_assoc]
  change ‖⟪Row.quarter u v X,P.map y⟫_ℂ‖ ≤ _
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hu (P.map.le_opNorm y) (norm_nonneg _) (norm_nonneg _))

theorem read_sample (P : Mode.Embedding s d j) (g : Scalar.Placement G j V d k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic B G.vacuum) (v : Cyclic (B).commutant G.vacuum)
    (X : Row.self B) (hb : Far b) :
    read P u v X (output s false hb) = ⟪X.val G.vacuum,j b.wave⟫_ℂ := by
  change ⟪Row.quarter u v X,P.map (output s false hb)⟫_ℂ = _
  rw [P.sample]
  refine ((Pose.unit g hg hk u v hb).leg X.val X.property.1).trans ?_
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,X.property.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
