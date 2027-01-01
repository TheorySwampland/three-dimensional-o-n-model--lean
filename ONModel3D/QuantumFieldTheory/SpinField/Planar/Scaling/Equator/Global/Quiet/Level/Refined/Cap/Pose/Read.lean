module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Disk
import Mathlib.Tactic.Positivity

/-! Remove the physical space: on each side a single magnetic vector reads every strictly exterior Euclidean source. -/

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

open Cap.Echo (Represents Two)
open Cayley (Far)
variable {W : Test Q c → ℂ}

def Reads (d : Scalar.Law Q c Δ) (φ : Test Q c → Test Q c) (W : Test Q c → ℂ) : Prop :=
  ∃ z : space Q, ∀ a, ∀ h : Far (φ a), W a = ⟪z,(turn d h).wave⟫_ℂ

theorem reads (g : Placement G j U d k) (hc : Cross.Full g.half) (hk : UnitPolar G j c)
    (h : Represents j B G.vacuum W)
    (hv : Acts (generators j c) G.vacuum U V)
    (he : conjugate V (P (ball 0 1)) = B)
    (φ : Test Q c → Test Q c) (hφ : ∀ a, V (j (φ a).wave) = j a.wave) :
    Reads d φ W := by
  obtain ⟨e,_⟩ := g.disk
  let f := e.moved hv he
  obtain ⟨y,_,_,hy⟩ := h f.cyclic f.dual
  let T := Disk.toDisk d.scales d.conformal d.plane one_pos
  let A := V.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (j.toContinuousLinearMap.comp T.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨A.adjoint y,fun a ha => ?_⟩
  have hp := transport hv he f.cyclic f.dual (unit g hc hk e.cyclic e.dual ha)
  rw [hφ] at hp
  rw [← hy _ _ hp,ContinuousLinearMap.adjoint_inner_left]
  rfl

def opposite (d : Scalar.Law Q c Δ) (w : ℂ) (hR : 0 < R) (a : Test Q c) :=
  near d w (one_div_pos.mpr hR) (a.circle d w one_pos)

structure Across (d : Scalar.Law Q c Δ) (w : ℂ) (R : ℝ) (W : Test Q c → ℂ) : Prop where
  outside : ∀ r : ℝ, R < r → ∀ hr : 0 < r, Reads d (near d w hr) W
  inside : ∀ r : ℝ, r < R → ∀ hr : 0 < r, Reads d (opposite d w hr) W

theorem across (g : Placement G j U d k) (hc : Cross.Full g.half) (hk : UnitPolar G j c)
    (m : Seamless P) (hC : Corner.Circles G)
    (hr : Disk.Reflections d.scales d.conformal d.plane G j)
    (h : Two P j G.vacuum w R W) :
    Across d w R W := by
  constructor
  · intro r hl hp
    obtain ⟨V,hV,he,hj⟩ := move g w hp
    exact reads g hc hk (h.inside r hl) hV he _ hj
  intro r hl hp
  obtain ⟨V,hV,he,hj⟩ := move g w (one_div_pos.mpr hp)
  obtain ⟨T,hT,hi,ht⟩ := swap (d := d) m hC hr w (one_div_pos.mpr hp)
  rw [one_div_one_div] at ht
  refine reads g hc hk (h.outside r hp hl)
    ((Scalar.inversion k g.sign hT d w one_pos hi).mul hV)
      (by rw [UniqueCFT.Geometry.Wedge.conjugate_mul,he,ht]) _ (fun a => ?_)
  change T (V (j (near d w (one_div_pos.mpr hp) (a.circle d w one_pos)).wave)) = _
  rw [hj,hi,Scalar.Test.circle_twice]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pose
end
