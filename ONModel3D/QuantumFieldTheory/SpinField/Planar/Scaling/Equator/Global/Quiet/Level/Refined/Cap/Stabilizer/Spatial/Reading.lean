module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mode.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Unique
import Mathlib.Tactic.Ring

/-! The row observed from any concentric disk is invariant under every spatial line reflection fixing its center. The testing radius can differ from the target radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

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

open Planar.Recovery.Plane.Footprint (planeLift)
open Pose (near)
open Stress.Insertion.Radial (spatial_inner)
variable {A : Test Q c → ℂ} {w : ℂ} {R ρ : ℝ}

theorem fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (d : Scalar.Law Q c Δ) (hR : 0 < R)
    (hA : ∀ (z : ℂ) {v : ℝ} (hv : 0 < v), v^2+R^2 = ‖z-w‖^2 →
      ∀ a, A (a.circle d z hv) = A a)
    (n : ℂ) (hn : ‖n‖ = 1) {hρ : 0 < ρ} {l : E}
    (hu : Mode.Reads s d A w hρ l) :
    spatial G₀ Δ (Stress.reflection (planeLift n)) l = l := by
  let Z := spatial G₀ Δ (Line.matrix n)
  have hh : ⟪l,Z l⟫_ℝ = ⟪l,l⟫_ℝ := by
    refine Mode.on_core s (A := (innerSL ℝ l).comp Z) (B := innerSL ℝ l) hu.inside ?_
    intro a ha
    obtain ⟨b,rfl⟩ := Port.onto d w hρ a
    have he := Line.chart d w hn hR hρ b
    have hb := exterior (Line.orthogonal hn) ha he
    change ⟪l,spatial G₀ Δ (Line.matrix n) (output s false ha)⟫_ℝ = ⟪l,output s false ha⟫_ℝ
    rw [← Mode.orthogonal s hν hS hp hQ d (Line.orthogonal hn) ha hb he,
      ← hu.observe _ hb,← hu.observe _ ha,Line.fixed d A hR hA hn b]
  have hi : ⟪Z l,Z l⟫_ℝ = ⟪l,l⟫_ℝ :=
    spatial_inner s.geometry.conformal (Line.orthogonal hn) l l
  change Z l = l
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,hi,real_inner_comm l (Z l),hh]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end
