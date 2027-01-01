module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Image

/-! Real wedge boosts on the row and small Euclidean tilts on the
test side are the two directions of a single holomorphic coefficient. -/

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
local notation "fₜ" => flow K₀ Δ

open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground boostAt boostAt_eq)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {G : Ground H} {V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {x : H}
    {M : VonNeumannAlgebra H} {Ω : H}

local notation "B" => planeNet G.net (ball 0 1)

/-- The local analytic orbit needed to differentiate each exterior test. -/
def Orbit (s : Radial.System Q Δ) (d : Scalar.Law Q c Δ) (U : Set ℝ)
    (L : ℝ → E →L[ℝ] ℂ) : Prop :=
  ∀ (b : Test Q c) (hb : Far b), ∃ F : ℂ → ℂ,
    (∀ t : ℝ, DifferentiableAt ℂ F t) ∧
    (∀ t ∈ U, L t (output s false hb) = F ((-t:ℝ):ℂ)) ∧
    ∀ᶠ θ in 𝓝 (0:ℝ), ∃ hg : b.Good θ, ∀ h : Far (b.turn d.tilts hg), ∀ t ∈ U,
      L t (output s false h) = F (((-t:ℝ):ℂ) + θ*Complex.I)

theorem orbit (P : Mode.Embedding s d j) (g : Scalar.Placement G j V d k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c)
    (u : Cyclic B G.vacuum) (v : Cyclic (B).commutant G.vacuum)
    (Y : ℝ → Row.self B)
    (hY : ∀ t ∈ U, (Y t).val G.vacuum = boostAt G.vacuum (G.net.cut 0) (Real.exp t) x) :
    Orbit s d U (fun t => read P u v (Y t)) ∧
      ∀ t ∈ U, ‖read P u v (Y t)‖ ≤ ‖x‖ * ‖P.map‖ := by
  have he (t : ℝ) (ht : t ∈ U) :
      (Y t).val G.vacuum = unitary (standard G.base.1 G.base.2) t x := by
    rw [hY _ ht,boostAt_eq G.base,Real.log_exp]
  refine ⟨fun b hb => ?_,fun t ht => (read_bound P u v (Y t)).trans_eq ?_⟩
  · obtain ⟨F,hF,h₀,hθ⟩ := image g.angular x b
    refine ⟨F,hF,fun t ht => ?_,?_⟩
    · rw [read_sample P g hg hk,he _ ht,h₀]
    filter_upwards [hθ] with θ h
    obtain ⟨hh,hs⟩ := h
    exact ⟨hh,fun hb t ht => by rw [read_sample P g hg hk,he _ ht,hs]⟩
  rw [he _ ht,LinearIsometryEquiv.norm_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
