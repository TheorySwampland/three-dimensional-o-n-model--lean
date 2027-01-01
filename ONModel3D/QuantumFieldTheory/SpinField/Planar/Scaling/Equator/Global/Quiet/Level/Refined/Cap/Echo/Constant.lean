module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Sides
import Mathlib.Tactic.Positivity

/-! A common quarter row fixes one response on every compact test, with no auxiliary circles remaining. -/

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

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)



variable {p₀ : ℂ} {κ b₀ δ i o t : ℝ}

open Cap.Mark (trial)
local notation "P" => M (ball 0 6)

omit [CompleteSpace H] in
theorem congr {F J : H → ℝ} (h : ∀ α : ℂ, ‖α‖ ≤ 1/2 → F (trial Ω α x) = J (trial Ω α x)) :
    value F Ω x = value J Ω x := by
  have hh (a : ℂ) (ha : ‖a‖ ≤ 1/2) :
      Local.response (weight F) Ω (a • x) = Local.response (weight J) Ω (a • x) := by
    have h₁ := h a ha
    have h₂ := h (-a) (by rwa [norm_neg])
    unfold trial at h₁ h₂
    rw [neg_smul,← sub_eq_add_neg] at h₂
    unfold Local.response weight
    rw [h₁,h₂]
  rw [value,value,hh _ (by norm_num : ‖(1:ℂ)/2‖ ≤ 1/2),
    hh _ (by norm_num : ‖Complex.I/2‖ ≤ 1/2)]

variable [TopologicalSpace.SeparableSpace H]

include hν hS hp hQ hn hΔ g in
theorem constant (h : Supply G j d) (hlo : 1/2 < Δ)
    (r : Refined.Surface.State G x s) (hr : Read.Dyadic.Regional G)
    (f : Reservoir.Charts M G.vacuum U L q) (hc : Cross.Full g.half)
    (hx : ‖x‖ = 1) (ho : Refined.Reading.Ordinary M x G.vacuum κ)
    (ht : 0 < t) (ha : Select.Aligned κ t (ball p₀ b₀))
    {u : Cyclic P G.vacuum} {v : Cyclic (P).commutant G.vacuum}
    (hp' : ∀ z ∈ generators j c, polar (standard u v) z ∈ L)
    (hw : Quest.Common M L u v κ t p₀ b₀ z)
    (hP : Pair M κ p₀ b₀ δ i o) {δ' i' o' : ℝ} (hP' : Pair M κ p₀ b₀ δ' i' o')
    (a : Test Q c) :
    value (innerForm M G.vacuum κ (step t) p₀ b₀ i o) G.vacuum (vector j a) =
      value (innerForm M G.vacuum κ (step t) p₀ b₀ i' o') G.vacuum (vector j a) := by
  refine congr fun α hα => Mark.unique hν hS hp hQ hn hΔ g hc r.scale hp'
    (hw.reads hP) (hw.reads hP') hα ?_ ?_ a
  · exact Mark.reading hν hS hp hQ hn hΔ g h hlo r hr f hc hx ho hP ht ha hα
  exact Mark.reading hν hS hp hQ hn hΔ g h hlo r hr f hc hx ho hP' ht ha hα

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
