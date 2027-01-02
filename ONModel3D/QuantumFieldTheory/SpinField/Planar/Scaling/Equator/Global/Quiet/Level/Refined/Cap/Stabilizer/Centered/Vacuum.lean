module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Unit

/-! The empty exterior source is the normalized vacuum on both sides of the physical embedding. -/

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

open Stress.Shear.Net.Window (Atom empty empty_radial empty_valid empty_raw interior_of_valid)
open UniqueCFT.Entropy.PulseWord.Algebra (expect_apply)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular (Cyclic)
open Metric

theorem empty_far (Q : FieldLaw 2) (c : ℝ) : Far (Scalar.empty Q c) := by
  simp [Far,Scalar.empty]

theorem empty_read (s : Radial.System Q Δ) (c : ℝ) :
    output s false (empty_far Q c) = Ω₀ := by
  let e : Atom := ⟨empty,interior_of_valid empty_valid⟩
  have he : Channel.exterior s false (empty_far Q c) = Plane.Vertex.outside s unit e := by
    apply Subtype.ext
    change Ward.packet s c 0 (Scalar.empty Q c).support = Stress.Shear.Net.Window.raw s.regular.products
      ((empty.invert Δ).place Δ unit 0)
    rw [empty_raw]
    apply Lp.ext
    filter_upwards [Ward.packet_ae s c 0 (Scalar.empty Q c).support,
      Stress.Shear.Net.Law.constant_ae (normalizedLaw Q)] with ω hw hv
    rw [hw,hv,Scalar.value_zero,exp_zero]
  rw [output,he,Plane.Vertex.read_outside]
  exact empty_radial s.geometry.conformal

theorem vacuum_mem (s : Radial.System Q Δ) (c : ℝ) : Ω₀ ∈ Mode.core s c := by
  rw [← empty_read s c]
  exact Mode.single s (empty_far Q c)

include g in
theorem vacuum_map (hc : Cross.Full g.half) (hk : Pose.UnitPolar G j c) :
    P.map Ω₀ = G.vacuum := by
  obtain ⟨b,_⟩ := g.disk
  have hh := (Pose.unit g hc hk b.cyclic b.dual (empty_far Q c)).leg
  rw [Scalar.empty_wave,g.unit] at hh
  rw [← empty_read s c,P.sample]
  apply Nest.unique (r := b.cyclic) (t := b.dual)
  intro Y hY
  rw [← inner_conj_symm,hh Y hY,← expect_apply,Quarter.vacuum_pair b.cyclic b.dual hY,
    inner_conj_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
