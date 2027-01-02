module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Centered.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Sector

/-! The internal action preserves the real magnetic space. The physical action and the radial action give the same mixed pairings. -/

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

open Conserved.Visibility (monochrome)

variable (s ho)

theorem twice (v : E) :
    A (A v) = v := by
  change (A * A) v = v
  rw [← map_mul,show halfTurn * halfTurn = 1 from rfl,map_one]
  rfl

theorem stable
    (hC : C₀ = monochrome Q Δ) (hv : v ∈ C₀) : A v ∈ C₀ := by
  rw [hC] at hv ⊢
  let B := (monochrome Q Δ).comap (A).toLinearEquiv.toLinearMap
  have hh : IsClosed (B : Set E) := (Conserved.Visibility.closed Q Δ).preimage (A).continuous
  suffices h : monochrome Q Δ ≤ B from h hv
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hh
  rintro _ ⟨n,y,hy,rfl⟩
  change A (Stress.Insertion.Radial.state (Stress.magneticExtension (normalizedKernel Q)) Δ
    (fun _ : Fin n => 0) y) ∈ monochrome Q Δ
  rw [Annulus.Symmetry.Physical.half_state s ho _ hy]
  exact Submodule.smul_mem _ _ (Conserved.Visibility.point y)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

variable {s}

include g hν hS hp hQ in
theorem pairing (ha : Far a) (hv : v ∈ C₀) :
    ⟪U (P.map (output s false ha)),P.map v⟫_ℂ =
      (⟪A (output s false ha),v⟫_ℝ : ℂ) := by
  refine Mode.on_core s
    («A» := ((innerSL ℂ (U (P.map (output s false ha)))).restrictScalars ℝ).comp P.map)
    (B := Complex.ofRealCLM.comp (innerSL ℝ (A (output s false ha)))) hv fun b hb => ?_
  change ⟪U (P.map (output s false ha)),P.map (output s false hb)⟫_ℂ = _
  have he : k.act (T₀ (Pose.turn d ha).wave) = T₀ (k.act (Pose.turn d ha).wave) := by
    exact (congrArg k.act ((Pose.turn d ha).circle_wave d Cayley.pole Cayley.positive)).trans
      ((Pose.turn d ha).reverse_circle k d Cayley.pole Cayley.positive).symm
  rw [P.sample,P.sample,g.sign,he,j.inner_map_map,LinearIsometryEquiv.inner_map_map,
    ← Port.first,← Port.first]
  exact gram s ho hν hS hp hQ k d ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
