module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Constant
import Mathlib.Tactic.Positivity

/-! Read a common vacuum row on compact tests which match in the given chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {a b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)
open Scalar (generators generated Acts)
open Cap.Cross (Leg)
open Disk (pole circle_pos)

variable {B D : VonNeumannAlgebra H} {Ω x z : H} {V : Motion H} {K : Submodule ℂ H} {C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
local notation "L" => generated (generators j c)

open Read.Mix (direction norm_direction)
variable {α : ℂ} {q : ℝ}

open Arc (Supply path)
open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)
local notation "M" => placed (planeNet G.net) s

variable {p₀ : ℂ} {κ b₀ δ i o t : ℝ}

structure Probe (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (K : Submodule ℂ H) (x l : H) :
    Prop where
  leg : Leg u v x l
  first : l ∈ K
  second : polar (standard u v) l ∈ K
  diagonal : Cross.Matches u v K x

def amplitude (j : space Q →ₗᵢ[ℂ] H) (Ω : H) (F : H → ℝ) (a : Test Q c) :=
  ((‖a.wave‖:ℂ)*2) * value F Ω (vector j a)

def Represents (j : space Q →ₗᵢ[ℂ] H) (B : VonNeumannAlgebra H) (Ω : H)
    (a : Test Q c → ℂ) :=
  ∀ (u : Cyclic B Ω) (v : Cyclic B.commutant Ω),
    ∃ (z : H) (Z : ℕ → Row.self B),
      Tendsto (fun n => Row.quarter u v (Z n)) atTop (𝓝 z) ∧
      ∀ (b : Test Q c) (l : H), Probe u v (generated (generators j c)) (j b.wave) l →
        ⟪z,l⟫_ℂ = a b

theorem normalized (h : Probe u v L (j a.wave) z) :
    Probe u v L (vector j a) (((‖a.wave‖⁻¹:ℝ):ℂ) • z) := by
  obtain ⟨z',hz,hp⟩ := h.diagonal
  rw [vector,map_smul]
  refine ⟨fun Y hy => ?_,Submodule.smul_mem _ _ h.first,?_,
    ⟨_,Submodule.smul_mem _ _ hz,Origin.scaled hp _⟩⟩
  · rw [inner_smul_right,h.leg _ hy,map_smul,inner_smul_right]
  rw [map_smulₛₗ]
  exact Submodule.smul_mem _ _ h.second

theorem represents {F : H → ℝ} (hK : Ω ∈ L)
    (h : Signal.Present L B Ω F) (hn : ∀ a : Test Q c, 1 ≤ ‖a.wave‖) :
    Represents j B Ω (amplitude j Ω F (c := c)) := by
  intro u v
  obtain ⟨y,Z,he⟩ := h u v
  refine ⟨y,Z,he.converges,fun a l hl => ?_⟩
  have q := normalized hl
  rw [amplitude,mul_assoc,recover he.reads hK q.leg q.first q.second q.diagonal,
    inner_smul_right,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ (zero_lt_one.trans_le (hn a)).ne',Complex.ofReal_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
