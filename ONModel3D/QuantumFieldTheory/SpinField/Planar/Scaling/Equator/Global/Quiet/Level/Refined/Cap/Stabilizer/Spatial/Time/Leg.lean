module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Embedding

/-! The unit disk polar image of each positive exterior leg has the prescribed mixed inner Channel.product against every magnetic mode. -/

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

include hR in
theorem image (ha : Far a) :
    J (P.map (output s false ha)) =
      j (Disk.toDisk d.scales d.conformal d.plane one_pos
        (back d (Pose.turn d ha)).wave) := by
  rw [P.sample,back_wave]
  have he : Disk.toDisk d.scales d.conformal d.plane one_pos (Pose.turn d ha).wave =
      (Cayley.transform d (Pose.turn d ha)).wave :=
    (Pose.turn d ha).circle_wave d Cayley.pole Cayley.positive
  rw [he]
  exact hR f g _

include hν hS hp hQ hR in
theorem pairing (ha : Far a) (hm : m ∈ Mode.core s c) :
    ⟪J (P.map (output s false ha)),P.map m⟫_ℂ =
      (⟪Z (output s false ha),m⟫_ℝ : ℂ) := by
  refine Mode.on_core s
    (A := ((innerSL ℂ (J (P.map (output s false ha)))).restrictScalars ℝ).comp P.map)
    (B := Complex.ofRealCLM.comp (innerSL ℝ (Z (output s false ha)))) hm fun b hb => ?_
  change ⟪J (P.map (output s false ha)),P.map (output s false hb)⟫_ℂ = _
  rw [image hR P f g ha,P.sample,j.inner_map_map,LinearIsometryEquiv.inner_map_map]
  exact gram s hν hS hp hQ d ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
