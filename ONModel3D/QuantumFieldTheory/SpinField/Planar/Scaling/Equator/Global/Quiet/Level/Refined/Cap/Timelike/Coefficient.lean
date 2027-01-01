module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Parallel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Horizontal
import Mathlib.Tactic.NormNum

/-! Two rows in the unit disk related by a small spatial shift have
the same primary reading when the first lies in the half disk. -/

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

def Positioned (b : Speed G T) (d : Scalar.Law Q c Δ) (j : space Q →ₗᵢ[ℂ] H) :=
  ∀ (w : ℂ) (l : Spacing) (a : Test Q c),
    (translation T (plane w) * scaling b (log l.val))
      (j (Pose.near d w l.property a).wave) = j a.wave

theorem same {X Y : Row.self B} (he : X.val G.vacuum = Y.val G.vacuum) :
    Row.quarter u v X = Row.quarter u v Y := by
  change Quarter.test u v X.val _ = Quarter.test u v Y.val _
  rw [Quarter.test,Quarter.test,X.property.2,Y.property.2,he]

include h g hg hk L

theorem horizontal (hv : Positioned b d j) (hw : 1/2+‖w‖ ≤ 1)
    (X Y : Row.self B) (hx : Inside G (1/2) (X.val G.vacuum))
    (he : translation T (plane w) (X.val G.vacuum) = Y.val G.vacuum)
    (hz : z.val ∈ Mode.core s c) :
    ⟪P.map z.val,Row.quarter u v X⟫_ℂ = ⟪P.map z.val,Row.quarter u v Y⟫_ℂ := by
  let l : Spacing := ⟨1/2,half_pos one_pos⟩
  obtain ⟨Z,hZ⟩ := hx.normalize L b l.property
  have h₁ : (translation T (plane 0) * scaling b (log l.val)) (Z.val G.vacuum) =
      X.val G.vacuum := by
    change T.op (plane 0) (scaling b (log (1/2)) (Z.val G.vacuum)) = _
    rw [hZ,show plane (0:ℂ) = 0 by rfl,T.zero]
    rfl
  have h₂ : (translation T (plane w) * scaling b (log l.val)) (Z.val G.vacuum) =
      Y.val G.vacuum := by
    change translation T (plane w) (scaling b (log (1/2)) (Z.val G.vacuum)) = _
    rw [hZ,he]
  have h₀ : l.val + ‖(0:ℂ)‖ ≤ 1 := by change 1/2 + ‖(0:ℂ)‖ ≤ 1; norm_num
  exact (P.horizontal h g hg hk u v h₀ Z X (hv 0 l) h₁ hz z.property.2 z.property.1).trans
    (P.horizontal h g hg hk u v (l := l) hw Z Y (hv w l) h₂ hz z.property.2 z.property.1).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
