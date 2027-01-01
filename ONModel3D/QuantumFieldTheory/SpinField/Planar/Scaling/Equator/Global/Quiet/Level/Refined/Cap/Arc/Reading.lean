module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The actual interior reading is regular on every magnetic arc with no prior assumption on stress or on modular invariance. -/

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

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)

include hν hS hp hQ hn hΔ g

open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)

variable [TopologicalSpace.SeparableSpace H] {p₀ : ℂ} {x : H} {κ a δ i o t : ℝ}

theorem reading (h : Supply G j d) (hlo : 1/2 < Δ)
    (r : Refined.Surface.State G x s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hx : ‖x‖ = 1) (ho : Refined.Reading.Ordinary M x G.vacuum κ)
    (hP : Pair M κ p₀ a δ i o) (ht : 0 < t) (ha : Select.Aligned κ t (ball p₀ a)) :
    Regular j d (innerForm M G.vacuum κ (step t) p₀ a i o) := by
  have hB := Quest.room (r.net.placed r.scale) hP.target.ratio
  obtain ⟨_,hF⟩ := Survey.front r hr hΩ hx ho hP hB.inside
  intro b hb w θ hθ
  have hg : b.Good θ := hθ.2.eq_or_lt.elim (fun he => he.symm ▸ hb)
    (fun hl => inside hb ⟨hθ.1,hl⟩)
  have h₀ := path_analytic hν hS hp hQ hn hΔ g w hg ⟨hθ.1,hθ.2.trans_lt (half_lt_self pi_pos)⟩
  obtain ⟨V,hV,hd,A,hA⟩ := regular hν hS hp hQ hn hΔ g h hlo r.net r.circles hr hΩ r.scale w hg
  have hf := (Survey.steady hF hA hV).criterion.rapid h₀
  have hm := (Survey.criterion r hr hΩ hx ho hP ht ha hB hd hA hV).criterion.rapid h₀
  have hz := Difference.analytic (analyticAt_const (v := (0:ℝ)) (x := θ))
  have hh := hf.sub (hz.sub hm)
  rw [show (fun _ : ℝ => (0:ℝ)) = 0 from rfl,zero_sub,sub_neg_eq_add] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
