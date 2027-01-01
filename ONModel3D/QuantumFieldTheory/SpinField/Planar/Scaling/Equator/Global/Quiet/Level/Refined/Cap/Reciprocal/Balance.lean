module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Reciprocal.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Interpret

/-! The inverted compact source transfers the exterior diagonal to the very same component. Complementary flux balance then applies without computing any overall constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open NonGaussian (betaChi)
open Scalar (generators generated Placement Acts)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate conjugate_mul)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric
open Pose (near)
open Fast (vector)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {B A : VonNeumannAlgebra H}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Ω x y : H} {F : H → ℝ}
local notation "L" => generated (generators j c)
local notation "P" => planeNet G.net


open Cap.Window (innerForm outerForm)
open Refined.Dyadic (step)
variable {p₀ : ℂ} {z : ℝ × ℝ} {b₀ i o δ T t ρ : ℝ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M" => Table.net G z
local notation "s₀" => Level.orbit z
local notation "w₀" => Level.orbit z • p₀
local notation "R₀" => Level.orbit z * b₀
local notation "F₀" => innerForm M G.vacuum (Loop.Ratio.radius z) (step t) p₀ b₀ i o
local notation "S₀" => outerForm M G.vacuum (Loop.Ratio.radius z) (step t) p₀ b₀ i o


theorem balance_on_cut (r : Echo.Sample G j d hΔ hT x z t)
    (hP : Pair M (Loop.Ratio.radius z) p₀ b₀ δ i o)
    (hR : 0 < R₀)
    (A : Ward.Component Q Δ)
    (hx : ∀ a : Test Q c, S₀ (vector j (a.circle d w₀ hR)) = F₀ (vector j a))
    (hi : ∀ a : Test Q c, F₀ (vector j a) = A.diagonal w₀ R₀ a)
    (hb : ∀ n, balance ρ (A.diagonal w₀ R₀ (Trial.cut d hT n))
      (A.diagonal w₀ (radius w₀ R₀) (Trial.cut d hT n)) = 0) :
    Trial.Fits G j d hΔ hT z p₀ b₀ ρ (A.diagonal w₀ R₀) := by
  have s := r.record.sample
  have m := (s.state.net.placed s.state.scale).planar
  obtain ⟨_,_,_,_,_,h⟩ := s.frame
  obtain ⟨_,hc⟩ := s.sequence_limit.prepare 1 one_pos
  have h₁ := m.isotone (ball_subset_ball (x := p₀) hP.cuts.lower.le)
  have h₂ := m.isotone (ball_subset_ball (x := p₀) hP.cuts.upper.le)
  refine tendsto_const_nhds.congr fun n => ?_
  let a := Trial.cut d hT n
  have he : ((a.circle d w₀ hR).circle d w₀ hR).wave = a.wave := by
    rw [← Scalar.Test.circle_wave,Scalar.Test.circle_twice]
  have hp := hx (a.circle d w₀ hR)
  rw [vector,he,hi] at hp
  have hu := Passage.pair M p₀ h₁ h₂ (h _ s.state.scale).2.vacuum
    (hc.units n) (Loop.Ratio.radius z) (step t)
  rw [Trial.sample,hi] at hu
  change 0 = balance ρ (A.diagonal w₀ R₀ a)
    (other (M (ball p₀ b₀)) (Collar.sequence j d hΔ hT n) G.vacuum (A.diagonal w₀ R₀ a))
  rw [Trial.sample,← hu]
  have he' : S₀ (vector j a) = A.diagonal w₀ (radius w₀ R₀) a :=
    hp.trans (swap A d hT n w₀ hR)
  rw [he']
  exact (hb n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Reciprocal
end
