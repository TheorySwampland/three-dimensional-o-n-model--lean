module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Extend
import Mathlib.Tactic.Ring

/-! Real quarter approximants force each observed row to be invariant under reflection of the time axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space)
open Scalar (Test)
open Stress (Tensor)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ θ : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {B : Tensor}

open Selection.Letter.Packet.Field
open Channel (output)
open Cayley (Far)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open Cap.Cross (Leg)
open Stress.Insertion.Radial (spatial)

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {x Ω y z : H}
    {U : Motion H} {M : VonNeumannAlgebra H}
    {u : Cyclic M Ω} {v : Cyclic M.commutant Ω}
    {p₁ : ℝ × ℝ} {T t : ℝ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
    {s : Radial.System Q Δ}

local notation "D" => planeNet G.net (ball 0 1)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

open UniqueCFT.Modular (polar polarReal standard conjugation_inner polar_twice)
open Stress.Insertion.Radial (spatial_inner)
local notation "B₀" => Stress.reflection (QFTInfra.CFT.axis 0)

variable (hR : Time.Real G j d) (P : Mode.Embedding s d j)
    (f : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (g : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    {l m : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}

local notation "J" => polar (standard f g)
local notation "Z" => spatial G₀ Δ B₀

open Scalar (generated generators Placement)
open Pose (near)
variable {A : Test Q c → ℂ} {w : ℂ} {ρ : ℝ} {hρ : 0 < ρ}
    {k : Keeps Q Level.Even.Sign.antipode}

local notation "Dρ" => planeNet G.net (ball w ρ)

include hν hS hp hQ hR in
theorem fixed (hU : Ward.Spin.Rotations (Mode.core s c))
    (g : Placement G j U d k) (hc : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (hA : Echo.Represents j Dρ G.vacuum A) (hu : Mode.Reads s d A w hρ l) :
    Z l = l := by
  obtain ⟨P⟩ := Mode.extend s d j hν hS hp hQ
  obtain ⟨f,g,z,hz,he⟩ := witness g hc hk hA hu P
  have hh : ⟪l,Z l⟫_ℝ = ⟪l,l⟫_ℝ := by
    rw [← he _ (hU _ orthogonal _ hu.inside),← he _ hu.inside,
      ← implement hν hS hp hQ hR P f g hU hu.inside]
    have hi : ⟪polar (standard f g) z,polar (standard f g) (P.map l)⟫_ℝ = ⟪z,P.map l⟫_ℝ :=
      (polarReal (standard f g)).inner_map_map _ _
    rwa [hz] at hi
  have hi : ⟪Z l,Z l⟫_ℝ = ⟪l,l⟫_ℝ := spatial_inner s.geometry.conformal orthogonal l l
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hi,real_inner_comm l (Z l),hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
