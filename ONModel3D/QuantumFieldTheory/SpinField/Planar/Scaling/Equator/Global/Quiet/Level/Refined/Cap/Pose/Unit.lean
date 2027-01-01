module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Transport

/-! An exterior magnetic source has a quarter leg given by a single quadrant test in the canonical unit chart. -/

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

open Cayley (Far low turnable transform pole positive)

def turn (d : Scalar.Law Q c Δ) {a : Test Q c} (ha : Far a) :=
  (transform d a).turn d.tilts (turnable (low d ha))

def UnitPolar (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (c : ℝ) :=
  ∀ (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum),
    ∀ z ∈ generators j c, polar (standard u v) z ∈ generated (generators j c)

local notation "T" => toDisk d.scales d.conformal d.plane one_pos

theorem unit (g : Placement G j U d k) (hc : Cross.Full g.half) (hk : UnitPolar G j c)
    (r : Cyclic (P (ball 0 1)) G.vacuum)
    (v : Cyclic (P (ball 0 1)).commutant G.vacuum)
    (ha : Far a) :
    Probe r v L (j a.wave) (j (T (turn d ha).wave)) := by
  obtain ⟨V,hv,hm,hj⟩ := g.invert one_pos
  have hV := Scalar.inversion k g.sign hv d Cayley.pole positive hj
  have h := hc.move hV hm
  let e := g.half.moved hV hm
  have he (b : Test Q c) : e.embed b.wave = j (T b.wave) := hj b.wave
  have hh : (transform d a).Good (-(π/2)) := turnable (low d ha)
  have hy : e.embed (transform d a).wave = j a.wave := by
    rw [he]
    exact congrArg j (a.circle_twice d Cayley.pole positive)
  have hx : e.embed (turn d ha).wave = j (T (turn d ha).wave) := he _
  rw [← hy,← hx]
  refine ⟨Mark.turn (d := d) e.angular hh,Scalar.basic (e.image _),hk _ _ _ (e.image _),?_⟩
  have hp := h (turn d ha) ((transform d a).upright d.tilts hh)
  rw [← (transform d a).back d.tilts hh]
  exact hp

theorem polar_one (g : Placement G j U d k) (hs : 0 < s)
    (h : ∀ (u : Cyclic (P (ball 0 s)) G.vacuum)
      (v : Cyclic (P (ball 0 s)).commutant G.vacuum),
      ∀ z ∈ generators j c, polar (standard u v) z ∈ L) :
    UnitPolar G j c := by
  obtain ⟨V,hV,hj,hm⟩ := g.scale s hs
  have he := hm 1 one_pos
  rw [mul_one] at he
  have ha := Scalar.dilation k g.sign hV c d.scales hs hj
  obtain ⟨e,_⟩ := g.normalized hs
  intro u v x hx
  have hh := h e.cyclic e.dual _ (ha.maps hx)
  rw [polar_move u v e.cyclic e.dual he hV] at hh
  have ht := sector ha.inverse hh
  change V.symm (V _) ∈ L at ht
  rwa [V.symm_apply_apply] at ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pose
end
