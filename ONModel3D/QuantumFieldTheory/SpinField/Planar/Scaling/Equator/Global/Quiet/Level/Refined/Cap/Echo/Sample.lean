module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Determine
import Mathlib.Tactic.Positivity

/-! The measured disk carries a two-sided complex vacuum response and is fixed by this response among matched regular forms. -/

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

open Loop.Ratio (radius)
variable {T : ℝ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T} {p₁ : ℝ × ℝ}
local notation "W" => Table.net G p₁
local notation "P" => W (ball 0 6)

structure Sample (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 1 ≤ T) (x : H) (p₁ : ℝ × ℝ) (t : ℝ) : Prop where
  record : Arc.Record G j d hΔ hT x p₁ t
  lower : 1/2 < Δ
  mirror : Disk.Reflections d.scales d.conformal d.plane G j
  kept : ∀ (u : Cyclic (Table.net G p₁ (ball 0 6)) G.vacuum)
      (v : Cyclic (Table.net G p₁ (ball 0 6)).commutant G.vacuum),
    ∀ z ∈ generators j c, polar (standard u v) z ∈ generated (generators j c)

variable [TopologicalSpace.SeparableSpace H]
    [(generated (generators j c)).HasOrthogonalProjection]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS hp hQ hn in
theorem Sample.disk (r : Sample G j d hΔ hT x p₁ t)
    (hP : Pair W (radius p₁) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius p₁) t (ball p₀ b₀)) :
    let F := innerForm W G.vacuum (radius p₁) (step t) p₀ b₀ i o
    Two W j G.vacuum p₀ b₀ (amplitude j G.vacuum F (c := c)) ∧
      ∀ (u : Cyclic P G.vacuum) (v : Cyclic (P).commutant G.vacuum)
        (y : H) (J : H → ℝ), Arc.Extension j d u v y J →
        (∀ a : Test Q c, amplitude j G.vacuum F a = amplitude j G.vacuum J a) →
        ∀ a : Test Q c, F (vector j a) = J (vector j a) := by
  have m := r.record.sample
  obtain ⟨U,k,g,hc,_,f⟩ := m.frame
  obtain ⟨u,v,w,hw,_,he⟩ := r.record.disk hP.target ha
  refine ⟨two hν hS hp hQ hn hΔ g r.record.supply m.state m.slit r.lower
    (f _ m.state.scale).2 hc m.unit m.ordinary (zero_lt_one.trans m.step.1) ha
    (r.kept u v) r.mirror hw (m.pairs p₀ b₀ hP.target) hP,?_⟩
  intro u' v' y J hJ hh
  exact he.unique (he.extension hP) ⟨identify g hc m.state.scale (r.kept u v)
    (Arc.one hν hS hp hQ hn d hΔ) (hw.reads hP) hJ.paired hh,hJ.regular⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Echo
end
