module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite exterior vacuum coefficient has a unique extension to compact positive probes. The inner and outer charges are independent of the auxiliary circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc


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
    {d : Scalar.Law Q c Δ} {b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)

local notation "M" => placed (planeNet G.net) s
local notation "B" => M (ball 0 6)
local notation "L" => Scalar.generated (Scalar.generators j c)


open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)

variable {p₀ : ℂ} {x z : H} {κ a δ i o t : ℝ}
    {F : H → ℝ}

structure Extension (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    {A : VonNeumannAlgebra H} {Ω : H} (u : Cyclic A Ω) (v : Cyclic A.commutant Ω)
    (z : H) (F : H → ℝ) : Prop where
  paired : Quest.Value u v (Scalar.generated (Scalar.generators j c)) F z
  regular : Regular j d F

structure Response (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (s κ t : ℝ) (p₀ : ℂ) (a : ℝ)
    (u : Cyclic (placed (planeNet G.net) s (ball 0 6)) G.vacuum)
    (v : Cyclic (placed (planeNet G.net) s (ball 0 6)).commutant G.vacuum)
    (z : H) : Prop where
  extension : ∀ {δ i o : ℝ}, Pair (placed (planeNet G.net) s) κ p₀ a δ i o →
    Extension j d u v z (innerForm (placed (planeNet G.net) s) G.vacuum κ (step t) p₀ a i o)
  unique : ∀ {F J : H → ℝ}, Extension j d u v z F → Extension j d u v z J →
    ∀ a : Test Q c, F (vector j a) = J (vector j a)

theorem Response.read {u : Cyclic B G.vacuum} {v : Cyclic (B).commutant G.vacuum}
    (h : Response G j d s κ t p₀ a u v z)
    (hf : Extension j d u v z F) (hP : Pair M κ p₀ a δ i o)
    (m : Seamless M) (hΩ : ‖G.vacuum‖ = 1) (q : Test Q c) (hx : ‖vector j q‖ = 1) :
    innerForm M G.vacuum κ (step t) p₀ a i o (vector j q) = F (vector j q) ∧
      outerForm M G.vacuum κ (step t) p₀ a i o (vector j q) =
        other (M (ball p₀ a)) (vector j q) G.vacuum (F (vector j q)) := by
  have he := h.unique (h.extension hP) hf q
  exact ⟨he,(Passage.pair M p₀ (m.planar.isotone (ball_subset_ball hP.cuts.lower.le))
    (m.planar.isotone (ball_subset_ball hP.cuts.upper.le)) hΩ hx κ (step t)).trans
      (congrArg (other _ _ _) he)⟩

variable [TopologicalSpace.SeparableSpace H]

theorem response (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)
    (h : Supply G j d) (hlo : 1/2 < Δ)
    (r : Refined.Surface.State G x s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1) (ho : Refined.Reading.Ordinary M x G.vacuum κ)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball p₀ a))
    {u : Cyclic B G.vacuum} {v : Cyclic (B).commutant G.vacuum}
    (hc : Quest.Common M L u v κ t p₀ a z) :
    Response G j d s κ t p₀ a u v z := by
  refine ⟨fun {_ _ _} hP => ⟨hc.reads hP,?_⟩,fun {_ _} h₁ h₂ =>
    unique hν hS hp hQ hn hΔ g h r.scale h₁.paired h₂.paired h₁.regular h₂.regular⟩
  exact reading hν hS hp hQ hn hΔ g h hlo r hr hΩ hx ho hP ht ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
