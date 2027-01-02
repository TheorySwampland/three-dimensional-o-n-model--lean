module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Gram

/-! The mixed signed Gram matrix identifies the internal half-turn from physical pairings. -/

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

theorem joint_record (k : Keeps Q Level.Even.Sign.antipode) (a b : Test Q c) :
    Cayley.joint Q c product a.f b.f =
      (⟪record s false (a.reverse k),record s false b⟫_ℝ : ℂ) := by
  rw [L2.inner_def]
  have hp : MeasurePreserving (fun ω => gain Q • ω) Q.toMeasure
      (normalizedLaw Q).toMeasure := Sphere.scale_law Q (gain Q)
  have hu := L2.integrable_inner (𝕜 := ℝ) (record s false (a.reverse k)) (record s false b)
  let F (z : Field 2) := ⟪record s false (a.reverse k) z,record s false b z⟫_ℝ
  have hm : AEStronglyMeasurable F (Measure.map (fun z => gain Q • z) Q.toMeasure) := by
    rw [hp.map_eq]
    exact hu.aestronglyMeasurable
  have hi := integral_map hp.measurable.aemeasurable hm
  rw [hp.map_eq] at hi
  change _ = ((∫ z, F z ∂(normalizedLaw Q).toMeasure : ℝ) : ℂ)
  rw [hi,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [Ward.packet_pull s (-c) _ a.support,Ward.packet_pull s c _ b.support]
    with w h₁ h₂
  change _ = (⟪Ward.packet s (-c) _ a.support (gain Q • w),
    Ward.packet s c _ b.support (gain Q • w)⟫_ℝ : ℂ)
  rw [h₁,h₂,Test.minus_value,Real.inner_apply,product]

theorem gram (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (k : Keeps Q Level.Even.Sign.antipode)
    (d : Scalar.Law Q c Δ) (ha : Far a) (hb : Far b) :
    ⟪k.act (Channel.turn d false ha).wave,(Channel.turn d false hb).wave⟫_ℂ =
      (⟪A (output s false ha),output s false hb⟫_ℝ : ℂ) := by
  let y : Radial.interior Q 0 unit :=
    ⟨record s false ((radial d a).reverse k),(Plane.chamber_mem s ..).mpr
      (Channel.visible s false _ (Channel.interior d false ha))⟩
  have hy := inward s ho (Channel.interiorRecord s d false ha) y (pulled s ho _ k)
  rw [entry hν hS hp hQ,joint,joint_record s k,← Channel.common s d false ha,← hy]
  exact congrArg Complex.ofReal (Radial.pairing s 0 unit y (Channel.exterior s false hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
