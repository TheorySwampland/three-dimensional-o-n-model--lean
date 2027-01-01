module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Implement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Frame

/-! Rotations of the selected physical space act on the radial modes by the same signed angle in coordinates one and two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space)
open Scalar (Test)
open Stress (Tensor)
open Stress.Insertion.Radial (planeFrame)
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

open Rigid.Special.Axis.Dilation (Space)
open Rigid.Special.Axis.MagneticNet.Shear (Implements)
open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Geometry.Pulse (develop isOpen_develop)
open UniqueCFT.Entropy.Pulse (planeNet_open)

variable {L : Translation H} {V : ℝ → Motion H}

theorem centered (hU : Implements G L (UniqueCFT.Cap.rotate θ) U) : Preserves G U := by
  refine ⟨hU.vacuum,?_⟩
  have he := hU.image _ (isOpen_develop (isOpen_ball (x := (0:ℂ)) (ε := 1)))
  have hi := develop_turn (Circle.exp (-θ)) (ball 0 1)
  have hh : (rotation (Circle.exp (-θ))) ⁻¹' ball (0:ℂ) 1 = ball 0 1 := by
    ext z
    rw [mem_preimage,mem_ball_zero_iff,LinearIsometryEquiv.norm_map,mem_ball_zero_iff]
  rw [hh] at hi
  rw [planeNet_open _ isOpen_ball,he]
  exact congrArg G.net.alg hi

variable (W : Space G L V)
    (hm : ∀ (θ : ℝ) (y : space Q), V θ (j y) = j ((turn_keeps hν hS hp hQ θ).act y))
include W hm

theorem rotation (θ : ℝ) (c : ℝ) : Realizes G j c (V θ) (planeFrame 1 2 θ) := by
  refine ⟨centered (W.turn θ),Stress.Insertion.Radial.plane_orthogonal (by decide) θ,?_⟩
  intro a
  let k := turn_keeps hν hS hp hQ θ
  exact ⟨spin k a,spin_value k a,(hm θ a.wave).trans (congrArg j (spin_wave k a).symm)⟩

theorem rotate (r : Echo.Sample G j d hΔ hT x p₁ t) (P : Mode.Embedding s d j)
    (θ : ℝ) {l : E} (hl : l ∈ Mode.core s c) :
    V θ (P.map l) = P.map (Stress.Insertion.Radial.turn G₀ Δ 1 2 θ l) :=
  (rotation hν hS hp hQ W hm θ c).intertwine hν hS hp hQ r P hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end
