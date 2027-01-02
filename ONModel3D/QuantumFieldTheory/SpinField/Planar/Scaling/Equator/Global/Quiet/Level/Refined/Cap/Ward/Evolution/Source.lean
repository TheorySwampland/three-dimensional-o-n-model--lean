module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Adjoint

/-! A source curve in the enclosing chart is admissible if its
contraction to the unit chart is an angular arc. This condition
already bounds the projected norm before contraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
variable {Q : FieldLaw 2} {Δ c : ℝ} {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s d j)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "C₀" => Mode.core s c
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open Rigid.Special.Axis.Dilation (Space)
open Thermal.Dose.Transport.Physical (inversion radial heats)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)
open Scalar (Test)
open Cayley (Far)
variable {V : ℝ → Motion H} (f : Space G T V)
    {W : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    (g : Scalar.Placement G j W d k)
local notation "A₀" => radial (inversion b) (scaling b) (heat f.clock)

abbrev Source (Q : FieldLaw 2) (c : ℝ) := {a : Test Q c // Far a}

def shrink (d : Scalar.Law Q c Δ) (hr : r ∈ Ioc (0:ℝ) 1) (a : Source Q c) : Source Q c :=
  ⟨_,Cayley.farther d a.property hr⟩

def turn (d : Scalar.Law Q c Δ) (hR : 1 ≤ R.val) (a : Source Q c) :=
  Pose.turn d (shrink d (ratio R hR) a).property

def Arc (d : Scalar.Law Q c Δ) (hR : 1 ≤ R.val) (p : ℝ → Source Q c) : Prop :=
  ∀ᶠ θ in 𝓝 (0:ℝ), ∃ h : (turn d hR (p 0)).Good θ,
    turn d hR (p θ) = (turn d hR (p 0)).turn d.tilts h

def observe (a : Source Q c) := P.map (Channel.output s false a.property)

theorem turn_size (d : Scalar.Law Q c Δ) (hR : 1 ≤ R.val) (a : Source Q c) :
    moment (turn d hR a) = moment a.val :=
  (pose_moment d _).trans (resize_moment d (ratio R hR).1)

omit [CompleteSpace H] in
theorem uniform {hR : 1 ≤ R.val} {p : ℝ → Source Q c} (hp : Arc d hR p) :
    ∀ᶠ θ in 𝓝 (0:ℝ), ‖observe P (p θ)‖ ≤ Real.sqrt (moment (p 0).val) := by
  filter_upwards [hp] with θ hθ
  obtain ⟨hθ,he⟩ := hθ
  have he' : moment (p θ).val = moment (p 0).val := by
    rw [← turn_size d hR,he,turn_moment d,turn_size d]
  exact (sample_bound P (p θ).property).trans_eq (congrArg Real.sqrt he')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
