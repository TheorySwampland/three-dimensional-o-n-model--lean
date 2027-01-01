module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Unit

/-! Centered Euclidean coordinates for both real sides of the same circular boundary. -/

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

open Cap.Scalar (generators generated Chart)
open UniqueCFT.Geometry.Wedge (mem_conjugate conjugate_inv conjugate_commutant)
open Disk (scale_keeps shiftKeeps toDisk)
open Cap.Echo (Probe)
local notation "P" => planeNet G.net

variable {r : Cyclic D Ω} {t' : Cyclic D.commutant Ω}

open Read.Cut (outer)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)

theorem swap (m : Seamless P) (hc : Corner.Circles G)
    (hr : Disk.Reflections d.scales d.conformal d.plane G j)
    (w : ℂ) (hR : 0 < R) :
    ∃ V : Motion H, V G.vacuum = G.vacuum ∧
      (∀ x, V (j x) = j (Disk.lawCircle d.scales d.conformal d.plane w one_pos x)) ∧
      conjugate V (P (ball w R)) = (P (ball w (1/R))).commutant := by
  obtain ⟨V,hV,hj,he⟩ := hr w one_pos
  refine ⟨V,hV,hj,le_antisymm ?_ ?_⟩
  · have h₂ : w ∉ ball w R \ sphere (w+1) 1 := fun hh => hh.2 (by simp)
    have h₃ := congrArg (conjugate V)
      ((Refined.Cell.circle m (w+1) one_pos).remove (A := ball w R) isOpen_ball isBounded_ball)
    rw [Read.Price.disk m hc _ (one_div_pos.mpr hR),h₃,he _ (isOpen_ball.sdiff isClosed_sphere) h₂]
    exact m.planar.isotone (Rail.outside hR)
  have h₁ : conjugate V (P (ball w R)).commutant ≤ P (ball w (1/R)) := by
    have hw : w ∉ outer w R := fun h => h (mem_closedBall_self hR.le)
    rw [Read.Price.disk m hc _ hR]
    exact (he _ isClosed_closedBall.isOpen_compl hw).trans_le (m.planar.isotone (Rail.inside hR))
  rw [← conjugate_commutant] at h₁
  simpa only [VonNeumannAlgebra.commutant_commutant] using anti h₁

def near (d : Scalar.Law Q c Δ) (w : ℂ) (hR : 0 < R) (a : Test Q c) :=
  (a.offset d.conformal w).resize d.scales hR

theorem move (g : Placement G j U d k) (w : ℂ) (hR : 0 < R) :
    ∃ V : Motion H, Acts (generators j c) G.vacuum U V ∧
      conjugate V (P (ball 0 1)) = P (ball w R) ∧
      ∀ a : Test Q c, V (j (near d w hR a).wave) = j a.wave := by
  obtain ⟨v,hv,hj,hm⟩ := g.scale R hR
  obtain ⟨u,hu,hn,hi⟩ := g.translate w R
  have he := hm 1 one_pos
  rw [mul_one] at he
  refine ⟨u*v,(Scalar.translation k g.sign hu c d.conformal w hi).mul
    (Scalar.dilation k g.sign hv c d.scales hR hj),?_,fun a => ?_⟩
  · rw [UniqueCFT.Geometry.Wedge.conjugate_mul,he,hn]
  change u (v (j (near d w hR a).wave)) = _
  rw [hj,near,Scalar.Test.resize_wave,Keeps.act_symm,hi,Scalar.Test.offset_wave,Keeps.act_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pose
end
