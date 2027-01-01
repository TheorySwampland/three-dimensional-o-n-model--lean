module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Prepare
import Mathlib.Tactic.Positivity

/-! Uniformity near any admissible angle for a vacuum perturbation of a magnetic arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark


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

include hν hS hp hQ hn hΔ g

variable [TopologicalSpace.SeparableSpace H] {p₀ : ℂ} {κ b₀ δ i o t : ℝ}

theorem regular (h : Supply G j d) (hlo : 1/2 < Δ)
    (r : Refined.Surface.State G x s) (hr : Read.Dyadic.Regional G)
    (f : Reservoir.Charts M G.vacuum U L q) (hc : Cross.Full g.half)
    (hα : ‖α‖ ≤ 1/2) (w : ℂ) (hb : b.Good θ) :
    let Z := trial G.vacuum α ∘ path j b d w
    ∃ V ∈ 𝓝 θ, Survey.Uniform M G.vacuum Z V ∧
      ∃ C : ℝ, ∀ u ∈ V, Fast.Ready (M (ball 0 6)) G.vacuum (Z u) C := by
  obtain ⟨V,hV,hd,D,hD⟩ := Arc.regular hν hS hp hQ hn hΔ g h hlo r.net r.circles hr
    f.vacuum r.scale w hb
  obtain ⟨R,hR,he⟩ := height hb d w r.scale
  obtain ⟨A,hA,ha⟩ := Arc.bound b d w hΔ
  obtain ⟨C,hC⟩ := local_disk hΔ g hc r.scale hR hA
  have h₁ := (Read.Dyadic.detects r.net r.circles hr).placed r.scale
  refine ⟨_,inter_mem hV ((Arc.near hb).and he),?_,10*D+1,fun u hu =>
    ready f.vacuum hα (hD _ hu.1)⟩
  intro a h₀
  refine uniform f hR hα h₁ (fun i => (hD _ (h₀ i).1).unit) (hd a fun i => (h₀ i).1)
    (C := C) ?_
  intro v hv i u t
  let e := Arc.point b d w (a i)
  have hm := hC v hv e (ha _ (h₀ i).2.1) (h₀ i).2.2 u t
  have hh := inv_le_one_of_one_le₀ (Arc.one hν hS hp hQ hn d hΔ e)
  change Data u t L (vector j e) C
  rw [vector,map_smul]
  exact scale hm _ (by rwa [abs_of_nonneg (by positivity : 0 ≤ ‖e.wave‖⁻¹)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
