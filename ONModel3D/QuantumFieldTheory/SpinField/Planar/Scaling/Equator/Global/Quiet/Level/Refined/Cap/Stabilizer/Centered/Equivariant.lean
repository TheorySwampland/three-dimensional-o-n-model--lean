module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Action

/-! The original physical magnetic sector and its real radial image carry the same half-turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open Critical hiding halfTurn
open Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space future)
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open Cayley (Far radial transform)
open Channel (turn shape compact record output)
open scoped Topology InnerProductSpace

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ c : ℝ} {a b : Test Q c} {k : Keeps Q Level.Even.Sign.antipode}
    (s : Radial.System Q Δ) (ho : OrthogonalLaw (normalizedLaw Q))
open Annulus.Symmetry (halfTurn action)
open Plane.Vertex (unit)
local notation "A" => action s ho halfTurn
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (generated generators Placement)
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {s} {ho} {d : Scalar.Law Q c Δ} {z x y : H}
    {v w : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    (P : Mode.Embedding s d j) (g : Placement G j U d k)

local notation "K₀" => generated (generators j c)
local notation "C₀" => Mode.core s c
local notation "T₀" => Disk.toDisk d.scales d.conformal d.plane one_pos
local notation "Ω₀" => Stress.Shear.Positive.vacuum (normalizedKernel Q) Δ

structure Intertwines (P : Mode.Embedding s d j) (ho : OrthogonalLaw (normalizedLaw Q))
    (U : Motion H) : Prop where
  stable : ∀ v ∈ Mode.core s c, action s ho halfTurn v ∈ Mode.core s c
  equivariant : ∀ v ∈ Mode.core s c, U (P.map v) = P.map (action s ho halfTurn v)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include g hν hS hp hQ in
theorem action_on (hj : Plane.Vertex.Joint Q) (ho : OrthogonalLaw (normalizedLaw Q)) :
    Intertwines P ho U := by
  have hs {w : E} (hw : w ∈ C₀) := stable s ho (Conserved.Visibility.core s hj d hν hS hp hQ) hw
  refine ⟨fun v hv => hs hv,fun v hv => ?_⟩
  refine Mode.on_core s
    («A» := (U.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).comp P.map)
    (B := P.map.comp (action s ho halfTurn).toContinuousLinearEquiv.toContinuousLinearMap)
    hv fun a ha => ?_
  let u := output s false ha
  let B := action s ho halfTurn
  have hu : u ∈ C₀ := Mode.single s ha
  have hw : B u ∈ C₀ := hs hu
  have he : ⟪U (P.map u),P.map (B u)⟫_ℂ = (⟪B u,B u⟫_ℝ : ℂ) :=
    pairing ho P g hν hS hp hQ ha hw
  have he' : ⟪P.map (B u),U (P.map u)⟫_ℂ = (⟪B u,B u⟫_ℝ : ℂ) := by
    rw [← inner_conj_symm,he,Complex.conj_ofReal]
  change U (P.map u) = P.map (B u)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,U.inner_map_map,he,he',P.gram u hu _ hu,
    P.gram _ hw _ hw,B.inner_map_map]
  simp only [sub_self]

variable {P}
variable (e : Intertwines P ho U)

include e in
theorem Intertwines.keeps (g : Placement G j U d k) (hz : z ∈ K₀) : U z ∈ K₀ := by
  let B := (K₀).comap U.toLinearEquiv.toLinearMap
  have hc : IsClosed (B : Set H) := (show IsClosed (K₀ : Set H) from isClosed_closure).preimage U.continuous
  refine (show K₀ ≤ B from P.total g hc ?_) hz
  intro v hv
  change U (P.map v) ∈ K₀
  rw [e.equivariant v hv]
  exact P.mem (e.stable v hv)

include e in
theorem Intertwines.twice (g : Placement G j U d k) (hz : z ∈ K₀) : U (U z) = z := by
  let L := U.toContinuousLinearEquiv.toContinuousLinearMap
  let B := L.comp L - ContinuousLinearMap.id ℂ H
  have h : K₀ ≤ B.ker := by
    refine P.total g B.isClosed_ker fun v hv => ?_
    change U (U (P.map v)) - P.map v = 0
    rw [e.equivariant v hv,e.equivariant _ (e.stable v hv),Centered.twice,sub_self]
  exact sub_eq_zero.mp (h hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
