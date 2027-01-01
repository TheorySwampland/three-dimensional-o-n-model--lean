module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Physical
import Mathlib.Tactic.Linarith

/-! Retain the exact magnetic embedding for the true source, its collars, and every local vacuum coefficient. -/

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
open Loop (patch)
open Loop.Ratio (radius)

variable {t T : ℝ} {x : H} {z : ℝ × ℝ} {hT : 1 ≤ T} {hΔ : Δ ∈ Ioo (0:ℝ) 1}

local notation "W" => Table.net G z

structure Record (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hT : 1 ≤ T) (x : H) (z : ℝ × ℝ) (t : ℝ) : Prop where
  sample : Collar.Sample G j d hΔ hT x z t
  supply : Supply G j d
  response : ∀ (p₀ : ℂ) (a : ℝ), Select.Aligned (radius z) t (ball p₀ a) →
    ∀ (u : Cyclic (Table.net G z (ball 0 6)) G.vacuum)
      (v : Cyclic (Table.net G z (ball 0 6)).commutant G.vacuum) (w : H),
      Quest.Common (Table.net G z) (Scalar.generated (Scalar.generators j c)) u v (radius z) t p₀ a w →
        Response G j d (Level.orbit z) (radius z) t p₀ a u v w

theorem record [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hlo : 1/2 < Δ) (h : Supply G j d) (r : Collar.Sample G j d hΔ hT x z t) :
    Record G j d hΔ hT x z t := by
  obtain ⟨U,k,g,_,_,f⟩ := r.frame
  have hΩ := (f _ r.state.scale).2.vacuum
  refine ⟨r,h,fun p₀ a ha u v w hc => ?_⟩
  exact response hν hS hp hQ hn hΔ g h hlo r.state r.slit hΩ r.unit r.ordinary
    (zero_lt_one.trans r.step.1) ha hc

theorem Record.disk [TopologicalSpace.SeparableSpace H]
    [(Scalar.generated (Scalar.generators j c)).HasOrthogonalProjection]
    (h : Record G j d hΔ hT x z t) {p₀ : ℂ} {a : ℝ}
    (hb : Target W (radius z) p₀ a) (ha : Select.Aligned (radius z) t (ball p₀ a)) :
    ∃ (u : Cyclic (W (ball 0 6)) G.vacuum)
      (v : Cyclic (W (ball 0 6)).commutant G.vacuum) (w : H),
      Quest.Common W L u v (radius z) t p₀ a w ∧ Quest.Approached W L u v p₀ a w ∧
      Response G j d (Level.orbit z) (radius z) t p₀ a u v w := by
  obtain ⟨u,v,w,hc,he,_⟩ := h.sample.disk hb ha
  exact ⟨u,v,w,hc,he,h.response p₀ a ha u v w hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
