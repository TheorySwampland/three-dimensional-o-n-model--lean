module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Curve

/-! The bounded angular derivative after radial heat leaves the
closed magnetic subspace invariant. It suffices to differentiate each
rotated compact source inside this same subspace. -/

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
local notation "fₜ" => Stress.Insertion.Radial.flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

variable {L : ℝ → Uniqueness.Rank.Radial.Wall.Read.space Q Δ →L[ℝ] ℂ}
    {V : Uniqueness.Rank.Radial.Wall.Read.space Q Δ →L[ℝ]
      Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {C : ℝ}
    (h : Joint Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

include h hν hS hp hQ

theorem preserves (s : Radial.System Q Δ) (d : Scalar.Law Q c Δ)
    (hr : r ∈ Ioc (0:ℝ) 1)
    (hv : ∀ x : E, HasDerivAt (fun θ => Stress.Insertion.Radial.turn K₀ Δ 0 2 θ (fₜ r x)) (V x) 0)
    {x : E} (hx : x ∈ Mode.core s c) : V x ∈ Mode.core s c := by
  let W := (Mode.core s c).comap V.toLinearMap
  have hw : IsClosed (W : Set E) := (Mode.closed s c).preimage V.continuous
  suffices he : Mode.core s c ≤ W from he hx
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hw
  rintro _ ⟨⟨b,hb⟩,rfl⟩
  change V (output s false hb) ∈ Mode.core s c
  refine tangent (Mode.closed s c) (hv _) ?_
  have ha := Cayley.farther d hb hr
  filter_upwards [(b.resize d.scales hr.1).good] with θ hg
  rw [← Mode.farther s h d false hb hr,← Mode.angle s hν hS hp hQ d ha hg]
  exact Mode.single s _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
