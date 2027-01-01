module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Read
import Mathlib.Tactic.Positivity

/-! On either side of the physical disk all compact radial tests evaluate a single complex function of their source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pose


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

theorem physical
    [TopologicalSpace.SeparableSpace H] [(generated (generators j c)).HasOrthogonalProjection]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x p₁ t)
    (hP : Pair W (radius p₁) p₀ b₀ δ i o)
    (ha : Select.Aligned (radius p₁) t (ball p₀ b₀)) :
    Across d (Level.orbit p₁ • p₀) (Level.orbit p₁ * b₀)
      (Echo.amplitude j G.vacuum (innerForm W G.vacuum (radius p₁) (step t) p₀ b₀ i o)) := by
  have m := r.record.sample
  obtain ⟨U,k,g,hc,_⟩ := m.frame
  have hs := m.state.scale
  have he := r.kept
  unfold Table.net at he
  rw [Scalar.position hs,smul_zero] at he
  have hk := polar_one g (mul_pos hs (by norm_num : (0:ℝ)<6)) he
  have hh := (r.disk hν hS hp hQ hn hP ha).1
  refine across g hc hk m.state.net m.state.circles r.mirror ⟨?_,?_⟩
  · intro R hR
    have ht := hh.inside _ ((lt_div_iff₀' hs).mpr hR)
    unfold Table.net at ht
    rw [Scalar.position hs,mul_div_cancel₀ _ hs.ne'] at ht
    exact ht
  intro R h₁ h₂
  have ht := hh.outside _ (div_pos h₁ hs) ((div_lt_iff₀' hs).mpr h₂)
  unfold Table.net at ht
  rw [Scalar.position hs,mul_div_cancel₀ _ hs.ne'] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pose
end
