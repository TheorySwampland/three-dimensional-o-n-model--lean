module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Room
import Mathlib.Tactic.Positivity

/-! The incoming spatial frame and the contraction to the chart radius preserve the spin subspace and incur exactly the required energy power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Critical Critical.Interaction Filter MeasureTheory Set Metric
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground boostAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Stress.Insertion.Radial (flow Eigen Lowest Primary primary_mem angles planeFrame plane_orthogonal)
open NonGaussian (betaChi)
open Real (exp log)
open scoped Topology InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Q : FieldLaw 2} {c Δ d r b t : ℝ} {m : ℕ}
    {j : space Q →ₗᵢ[ℂ] H} {s : Radial.System Q Δ}
    {a : Scalar.Law Q c Δ} (P : Mode.Embedding s a j)
    {x y : H}
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "A₀" => angles s.geometry.conformal s.geometry.bounded d
local notation "C₀" => Mode.core s c
local notation "V₀" => Primary G₀ Δ d

open Ward.Spin (Rotations frame frame_eigen frame_val)
open Stress.Insertion.Radial (spatial turn spatial_inner)
open UniqueCFT.Geometry.Wedge (Translation)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling disk disk_standard)
variable [CompleteSpace H] {G : Ground H} {U W : Motion H}
    {T : Translation H} {V : ℝ → Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {B : VonNeumannAlgebra H} {Ω : H}
local notation "D₁" => planeNet G.net (ball 0 1)

open UniqueCFT.Geometry.Wedge (conjugate_mul conjugate_inv)
open UniqueCFT.Modular.Inclusion (Kinematics boostAt_eq)
open Thermal.Dose.Transport.Physical (disk_dilate)
variable {w C R θ σ : ℝ}
local notation "M₀" => boostAt G.vacuum (G.net.cut 0)

variable (h : Joint Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (g : Scalar.Placement G j W a k) (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
local notation "L₀" => Submodule.topologicalClosure (LinearMap.range (Row.quarter u v))

variable {P} (f : Space G T V) (b₀ : Speed G T)
local notation "Z₀" => scaling b₀ (log r)

include f in
theorem Priced.undo (a₀ : Priced P d m b y) (hw : Rotations C₀)
    (hy : y ∈ L₀)
    (hv : ∀ θ : ℝ, ∀ z ∈ C₀, V θ (P.map z) = P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 θ z))
    (θ : ℝ) :
    Priced P d m b (Carry.push u v u v (fixed f θ) (reverse f θ) y) :=
  a₀.rotate hw u v (fixed f θ) (reverse f θ) (rotation f θ) hy
    (plane_orthogonal (by decide : (1:Fin 3) ≠ 2) θ) (hv θ)

theorem scale_fixed (b₀ : Speed G T) (r : ℝ) :
    scaling b₀ (log r) G.vacuum = G.vacuum :=
  unitary_vacuum _ _ _

include f in
theorem start (hr : r ∈ Ioc (0:ℝ) 1) (θ : ℝ) :
    conjugate ((V θ)⁻¹*Z₀) D₁ ≤ D₁ :=
  Carry.product (shrink f b₀ hr) (reverse f θ)

include f h g hg hk in
theorem Priced.beginning (a₀ : Priced P d m b y) (hw : Rotations C₀)
    (hy : y ∈ L₀)
    (hv : ∀ θ : ℝ, ∀ z ∈ C₀, V θ (P.map z) = P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 θ z))
    (hr : r ∈ Ioc (0:ℝ) 1)
    (hs : ∀ b : Scalar.Test Q c, Z₀ (j (Pose.near a 0 hr.1 b).wave) = j b.wave)
    (θ : ℝ) (hf : ((V θ)⁻¹*Z₀) G.vacuum = G.vacuum) :
    Priced P d m (b*r^d) (Carry.push u v u v hf (start f b₀ hr θ) y) := by
  have hs' := scale_fixed b₀ r
  have hi := shrink f b₀ hr
  have a₁ := a₀.dilate h g hg hk u v hs' hi hy hr hs
  have h₁ := Carry.push_mem u v u v hs' hi hy
  rw [Carry.combine u v u v u v hs' (fixed f θ) hi (reverse f θ) hf _ rfl hy]
  exact a₁.undo u v f hw h₁ hv θ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
