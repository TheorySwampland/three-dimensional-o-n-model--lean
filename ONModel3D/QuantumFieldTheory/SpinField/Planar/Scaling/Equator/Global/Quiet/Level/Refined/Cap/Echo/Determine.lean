module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Two
import Mathlib.Tactic.Positivity

/-! The exterior legs determine the whole magnetic part of the quarter row, including all diagonal readings. -/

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

variable {F J : H → ℝ} {y : H}

theorem read_probe (h : Quest.Value u v L F z) (hK : Ω ∈ L)
    (a : Test Q c) (ha : 1 ≤ ‖a.wave‖) (l : H) (hl : Probe u v L (j a.wave) l) :
    ⟪z,l⟫_ℂ = amplitude j Ω F a := by
  have q := normalized hl
  rw [amplitude,mul_assoc,recover h hK q.leg q.first q.second q.diagonal,
    inner_smul_right,← mul_assoc,← Complex.ofReal_mul,
    mul_inv_cancel₀ (zero_lt_one.trans_le ha).ne',Complex.ofReal_one,one_mul]

theorem determine (g : Scalar.Chart B Ω U (generators j c) d k) (h : Cross.Full g)
    (hr : ∀ x ∈ generators j c, polar (standard u v) x ∈ L)
    (hK : Ω ∈ L) (hn : ∀ a : Test Q c, 1 ≤ ‖a.wave‖)
    (hF : Quest.Value u v L F z) (hJ : Quest.Value u v L J y)
    (he : ∀ a : Test Q c, amplitude j Ω F a = amplitude j Ω J a) :
    ∀ x ∈ L, ⟪z,x⟫_ℂ = ⟪y,x⟫_ℂ := by
  let T := ContinuousLinearMap.id ℂ H
  let D := (innerSL ℂ (z-y)).ker
  have hd : IsClosed (D : Set H) := (innerSL ℂ (z-y)).isClosed_ker
  have hh : ∀ x ∈ generators g.embed c, T x ∈ D := by
    refine Scalar.generate (c := c) d.conformal g.angular hd T ?_
    intro a ha
    obtain ⟨b,hb⟩ := g.image (a.turn d.tilts ha)
    change j b.wave = g.embed (a.turn d.tilts ha).wave at hb
    have hp : Probe u v L (j b.wave) (g.embed a.wave) := by
      rw [hb]
      refine ⟨?_,Scalar.basic (g.image a),hr _ (g.image a),h a ha⟩
      intro A hA
      rw [Scalar.quarter a g.angular hA ha,ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    change ⟪z-y,g.embed a.wave⟫_ℂ = 0
    rw [inner_sub_left,read_probe hF hK b (hn b) _ hp,read_probe hJ hK b (hn b) _ hp,he,sub_self]
  rw [g.sector] at hh
  intro a ha
  have hm : ⟪z-y,a⟫_ℂ = 0 := Scalar.map_generated T hd hh ha
  rwa [inner_sub_left,sub_eq_zero] at hm

theorem identify (g : Placement G j U d k)
    (h : Cross.Full g.half) (hs : 0 < s)
    {u : Cyclic (M (ball 0 6)) G.vacuum} {v : Cyclic (M (ball 0 6)).commutant G.vacuum}
    (hr : ∀ x ∈ generators j c, polar (standard u v) x ∈ L)
    (hn : ∀ a : Test Q c, 1 ≤ ‖a.wave‖)
    (hF : Quest.Value u v L F z) (hJ : Quest.Value u v L J y)
    (he : ∀ a : Test Q c, amplitude j G.vacuum F a = amplitude j G.vacuum J a) :
    Quest.Value u v L J z := by
  have hK : G.vacuum ∈ L := Scalar.basic ⟨Scalar.empty Q c,by simp only [Scalar.empty_wave,g.unit]⟩
  obtain ⟨f,hf⟩ : ∃ f : Scalar.Chart (M (ball 0 6)) G.vacuum U (generators j c) d k,
      Cross.Full f := by
    rw [Scalar.position hs,smul_zero]
    exact Cross.disk g h _ (by positivity)
  intro x a hp hx ha
  exact (determine f hf hr hK hn hF hJ he _ ha).trans (hJ _ _ hp hx ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
