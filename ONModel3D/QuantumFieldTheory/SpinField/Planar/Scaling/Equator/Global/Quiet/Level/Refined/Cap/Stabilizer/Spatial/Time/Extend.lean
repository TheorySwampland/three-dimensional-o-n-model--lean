module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Restriction
import Mathlib.Tactic.Ring

/-! The physical polar conjugation implements time reflection on the entire real magnetic sector whenever the orthogonal action preserves that sector. -/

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

variable (hU : Ward.Spin.Rotations (Mode.core s c))
include hν hS hp hQ hR hU

theorem branch (ha : Far a) :
    J (P.map (output s false ha)) = P.map (Z (output s false ha)) := by
  let v := output s false ha
  have hv : v ∈ Mode.core s c := Mode.single s ha
  have hw := hU _ orthogonal _ hv
  have hi : ⟪J (P.map v),J (P.map v)⟫_ℂ = (⟪v,v⟫_ℝ : ℂ) :=
    (conjugation_inner (standard f g) (P.map v) (P.map v)).trans (P.gram v hv v hv)
  have he : ⟪J (P.map v),P.map (Z v)⟫_ℂ = (⟪Z v,Z v⟫_ℝ : ℂ) :=
    pairing hν hS hp hQ hR P f g ha hw
  have hj : ⟪P.map (Z v),J (P.map v)⟫_ℂ = (⟪Z v,Z v⟫_ℝ : ℂ) := by
    rw [← inner_conj_symm,he,Complex.conj_ofReal]
  change J (P.map v) = P.map (Z v)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hi,he,hj,P.gram _ hw _ hw,
    spatial_inner s.geometry.conformal orthogonal]
  ring

theorem implement (hl : l ∈ Mode.core s c) :
    J (P.map l) = P.map (Z l) :=
  Mode.on_core s (A := (polarReal (standard f g)).toContinuousLinearMap.comp P.map)
    (B := P.map.comp Z) hl fun _ ha => branch hν hS hp hQ hR P f g hU ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Time
end
