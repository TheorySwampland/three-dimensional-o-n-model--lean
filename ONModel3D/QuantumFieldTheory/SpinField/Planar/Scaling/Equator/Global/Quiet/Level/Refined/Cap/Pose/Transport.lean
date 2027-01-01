module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Actual

/-! Transport the polar condition and the two leg readings by a vacuum-preserving chart change. -/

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

theorem polar_move (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (r : Cyclic D Ω) (t' : Cyclic D.commutant Ω)
    (hb : conjugate V B = D) (hu : V Ω = Ω) (a : H) :
    polar (standard r t') (V a) = V (polar (standard u v) a) := by
  refine Nest.unique (r := r) (t := t') fun Y hy => ?_
  let X := V.conjStarAlgEquiv.symm Y
  have hx : X ∈ B := mem_conjugate.mp (show Y ∈ conjugate V B from hb.symm ▸ hy)
  have he : V.conjStarAlgEquiv X = Y := V.conjStarAlgEquiv.apply_symm_apply _
  rw [Mark.dual r t' _ hy,← he,← map_star,← Scalar.test_move u v r t' hb hu hx,
    ← Scalar.test_move u v r t' hb hu (star_mem hx),V.inner_map_map,V.inner_map_map,
    Mark.dual u v _ hx]

omit [CompleteSpace H] in
theorem sector {S : Set H} (h : Acts S Ω U V) (hx : x ∈ generated S) :
    V x ∈ generated S :=
  Scalar.map_generated V.toContinuousLinearEquiv.toContinuousLinearMap
    isClosed_closure (fun _ he => Scalar.basic (h.maps he)) hx

theorem transport {S : Set H} (h : Acts S Ω U V) (hb : conjugate V B = D)
    (r : Cyclic D Ω) (t' : Cyclic D.commutant Ω)
    (hp : Probe u v (generated S) x z) : Probe r t' (generated S) (V x) (V z) := by
  refine ⟨?_,sector h hp.first,?_,?_⟩
  · intro Y hy
    let X := V.conjStarAlgEquiv.symm Y
    have hx : X ∈ B := mem_conjugate.mp (show Y ∈ conjugate V B from hb.symm ▸ hy)
    have he : V.conjStarAlgEquiv X = Y := V.conjStarAlgEquiv.apply_symm_apply _
    rw [← he,← Scalar.test_move u v r t' hb h.fixed hx,V.inner_map_map,hp.leg _ hx,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_apply,
      ← V.inner_map_map Ω (X x),h.fixed]
  · rw [polar_move u v r t' hb h.fixed]
    exact sector h hp.second
  have hh := hp.diagonal
  have hi : conjugate V⁻¹ D = B := by rw [← hb,conjugate_inv]
  apply Origin.pull (h := u) (h' := v) r t' hi h.inverse
  change Cross.Matches u v (generated S) (V.symm (V x))
  rwa [V.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pose
end
