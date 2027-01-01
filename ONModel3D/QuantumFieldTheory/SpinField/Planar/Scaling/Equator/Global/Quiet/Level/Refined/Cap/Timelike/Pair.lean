module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Result

/-! Horizontal primary equality is preserved when both rows trace
one common path of Lorentz boosts in the disk. -/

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

include h hν hS hp hQ g hg hk

theorem pair (X Y : ℝ → Row.self B)
    (hx : ∀ a ∈ window, (X a).val G.vacuum = W (exp a) x)
    (hy : ∀ a ∈ window, (Y a).val G.vacuum = W (exp a) y)
    (he : ∀ w : D, w.val ∈ Mode.core s c →
      ⟪P.map w.val,Row.quarter u v (X 0)⟫_ℂ = ⟪P.map w.val,Row.quarter u v (Y 0)⟫_ℂ)
    (hz : z.val ∈ Mode.core s c) :
    ⟪P.map z.val,Row.quarter u v (X (log 2))⟫_ℂ =
      ⟪P.map z.val,Row.quarter u v (Y (log 2))⟫_ℂ := by
  obtain ⟨F,R,hF,hR,hD,hc⟩ := spin h hν hS hp hQ d hz
  have ho : IsOpen window := isOpen_Ioo
  have hw : IsPreconnected window := isPreconnected_Ioo
  rw [Rapidity.result s h hν hS hp hQ d P g hg hk u v X hx ho hw start finish hz hF hR hD,
    Rapidity.result s h hν hS hp hQ d P g hg hk u v Y hy ho hw start finish hz hF hR hD,
    he _ (hc (log 2)).1,he _ (hc (log 2)).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
