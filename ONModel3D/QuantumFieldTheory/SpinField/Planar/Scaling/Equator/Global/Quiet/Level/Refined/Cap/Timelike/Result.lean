module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The magnetic primary reading on a small time translate of a
dilated unit disk depends only on the dilation. Both copies use the
same physical vacuum and the same Euclidean embedding. -/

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

theorem result (hv : Positioned b d j) (ht : l.val+|t| ≤ 1/64)
    (X Y : Row.self B)
    (he : (clock T t * scaling b (log l.val)) (X.val G.vacuum) = Y.val G.vacuum)
    (hz : z.val ∈ Mode.core s c) :
    ⟪P.map z.val,Row.quarter u v Y⟫_ℂ = l.val^m • ⟪P.map z.val,Row.quarter u v X⟫_ℂ := by
  obtain ⟨ha,hy⟩ := small L b l.property ht X
  obtain ⟨A,hA⟩ := ha.row (by norm_num)
  have hA' : Inside G (1/32) (A.val G.vacuum) := by rwa [hA]
  change clock T t (scaling b (log l.val) (X.val G.vacuum)) = Y.val G.vacuum at he
  rw [he] at hy
  obtain ⟨h₁,h₂⟩ := lengths l.property ht
  have hw : l.val+‖offset t‖ ≤ 1 := h₁.trans (by norm_num)
  have hl : translation T (plane (bridge t)) (W (exp (-log 2)) (A.val G.vacuum)) =
      W (exp (-log 2)) (Y.val G.vacuum) := by
    rw [hA,parallel L,he]
  refine (shift h hν hS hp hQ P g hg hk u v K L b hv h₂ A Y hA' hy hl hz).symm.trans ?_
  exact P.horizontal h g hg hk u v hw X A (hv _ l) hA.symm hz z.property.2 z.property.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
