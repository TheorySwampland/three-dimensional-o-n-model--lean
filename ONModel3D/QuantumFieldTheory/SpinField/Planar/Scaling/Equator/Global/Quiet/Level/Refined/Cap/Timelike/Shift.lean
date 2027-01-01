module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Pair

/-! Apply the fixed boost to two small row vectors whose inverse
boosts differ by a horizontal translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike

open Critical Critical.Interaction Filter Set MeasureTheory
open Planar.Recovery.Plane (space)
open NonGaussian (betaChi)
open Scalar (Test)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Channel (output)
open Cayley (Far)
open Stress.Insertion.Radial (flow Primary angles)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ r t m : ℝ} {d : Scalar.Law Q c Δ} {b : Test Q c}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {s : Radial.System Q Δ} {U : Set ℝ}

local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "fₜ" => flow K₀ Δ

local notation "D" => Primary K₀ Δ m
local notation "A₀" => angles s.geometry.conformal s.geometry.bounded m

variable (h : Joint Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Geometry.Wedge (Motion Translation)
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Entropy.Pulse (planeNet)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (clock scaling)
open Metric
open Real (exp log)
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {G : Ground H} {V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {x y : H}
    {T : Translation H} {R : ℝ → Motion H} {w : ℂ} {l : Spacing} {z : Stress.Insertion.Radial.Primary (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ m}

local notation "B" => planeNet G.net (ball 0 1)
local notation "W" => boostAt G.vacuum (G.net.cut 0)

variable (P : Mode.Embedding s d j) (g : Scalar.Placement G j V d k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (K : Kinematics G) (L : Space G T R) (b : Speed G T)

include h hν hS hp hQ g hg hk K L

theorem shift (hv : Positioned b d j) (hw : 1/2+‖w‖ ≤ 1)
    (X Y : Row.self B) (hx : Inside G (1/32) (X.val G.vacuum))
    (hy : Inside G (1/32) (Y.val G.vacuum))
    (he : translation T (plane w) (W (exp (-log 2)) (X.val G.vacuum)) =
      W (exp (-log 2)) (Y.val G.vacuum))
    (hz : z.val ∈ Mode.core s c) :
    ⟪P.map z.val,Row.quarter u v X⟫_ℂ = ⟪P.map z.val,Row.quarter u v Y⟫_ℂ := by
  obtain ⟨A,hA,h₀,ha,h₁⟩ := trajectory K hx
  obtain ⟨C,hC,h₂,hc,_⟩ := trajectory K hy
  have hm : Inside G (1/2) ((A 0).val G.vacuum) := h₀.symm ▸ h₁
  have ht : translation T (plane w) ((A 0).val G.vacuum) = (C 0).val G.vacuum := by
    rw [h₀,h₂,he]
  rw [← same u v ha,← same u v hc]
  exact pair h hν hS hp hQ P g hg hk u v A C hA hC
    (fun _ hq => horizontal h P g hg hk u v L b hv hw (A 0) (C 0) hm ht hq) hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
