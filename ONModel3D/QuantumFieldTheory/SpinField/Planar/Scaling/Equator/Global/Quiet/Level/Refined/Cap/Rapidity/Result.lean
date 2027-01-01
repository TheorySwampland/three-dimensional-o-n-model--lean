module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Law

/-! An actual wedge boost transports a magnetic primary coefficient
by the finite-dimensional imaginary rotation on the same primary
space. The path is tested on the unit disk throughout. -/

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

open Stress.Insertion.Radial (Primary angles)
open Complex (I)
open scoped ComplexConjugate

local notation "D" => Primary K₀ Δ m

theorem result (s : Radial.System Q Δ) (h : Joint Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (d : Scalar.Law Q c Δ)
    (P : Mode.Embedding s d j) (g : Scalar.Placement G j V d k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic B G.vacuum) (v : Cyclic (B).commutant G.vacuum)
    (Y : ℝ → Row.self B)
    (hY : ∀ t ∈ U, (Y t).val G.vacuum = boostAt G.vacuum (G.net.cut 0) (Real.exp t) x)
    (ho : IsOpen U) (hc : IsPreconnected U) (h₀ : 0 ∈ U) (ht : t ∈ U)
    {z : D} (hz : z.val ∈ Mode.core s c) {F R : ℝ → D} (hF : F 0 = z) (hR : R 0 = 0)
    (he : ∀ a, HasDerivAt F (-(angles s.geometry.conformal s.geometry.bounded m).Y (R a)) a ∧
      HasDerivAt R ((angles s.geometry.conformal s.geometry.bounded m).Y (F a)) a) :
    ⟪P.map z.val,Row.quarter u v (Y t)⟫_ℂ =
      ⟪P.map (F t).val,Row.quarter u v (Y 0)⟫_ℂ +
        I * ⟪P.map (R t).val,Row.quarter u v (Y 0)⟫_ℂ := by
  obtain ⟨hd,hL⟩ := orbit P g hg hk u v Y hY
  have hh := law h hν hS hp hQ ho hc h₀ ht hd hL hz hF hR he
  change ⟪Row.quarter u v (Y t),P.map z.val⟫_ℂ =
    ⟪Row.quarter u v (Y 0),P.map (F t).val⟫_ℂ -
      I * ⟪Row.quarter u v (Y 0),P.map (R t).val⟫_ℂ at hh
  simpa only [map_sub,map_mul,inner_conj_symm,Complex.conj_I,neg_mul,sub_neg_eq_add]
    using congrArg (starRingEnd ℂ) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
