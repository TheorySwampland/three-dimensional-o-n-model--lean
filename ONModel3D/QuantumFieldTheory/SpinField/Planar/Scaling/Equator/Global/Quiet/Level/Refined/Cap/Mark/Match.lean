module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Uniform
import Mathlib.Tactic.Positivity

/-! Exact matching of a vacuum perturbation in any chart that reflects the magnetic sector. -/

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

open Quarter (Pairs test)
open Read.Mix (direction norm_direction)
open scoped ComplexConjugate
variable {r : Cyclic D Ω} {t : Cyclic D.commutant Ω} {l y : H} {α : ℂ}

theorem invariant {S : Set H} (h : ∀ z ∈ S, polar (standard u v) z ∈ generated S)
    (hx : x ∈ generated S) : polar (standard u v) x ∈ generated S := by
  let J := polar (standard u v)
  have hh : ∀ x ∈ Submodule.span ℂ S, J x ∈ generated S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add z w _ _ hz hw => rw [map_add]; exact Submodule.add_mem _ hz hw
    | smul a z _ hz => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hz
  exact closure_minimal (s := (Submodule.span ℂ S : Set H)) (t := J ⁻¹' (generated S : Set H))
    (fun z hz => hh z hz) (isClosed_closure.preimage J.continuous) hx

theorem trial_matches (hK : Ω ∈ K) (hr : ∀ z ∈ K, polar (standard u v) z ∈ K)
    (h : Data u v K x C) (α : ℂ) : Cross.Matches u v K (trial Ω α x) := by
  obtain ⟨⟨z,hz,hp⟩,l,hl,_,he⟩ := h
  have hh := Origin.scaled (Cross.perturb he hp α) ‖Ω + α • x‖⁻¹
  rw [Complex.ofReal_inv] at hh
  exact ⟨_,K.smul_mem _ (K.add_mem (K.add_mem (K.add_mem hK
    (K.smul_mem _ hl)) (K.smul_mem _ (hr _ hl))) (K.smul_mem _ hz)),hh⟩

theorem remote (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)
    (h : Cross.Full g.half) (hs : 0 < s)
    (u : Cyclic (placed (planeNet G.net) s (ball 0 6)) G.vacuum)
    (v : Cyclic (placed (planeNet G.net) s (ball 0 6)).commutant G.vacuum)
    (a : Test Q c) (ha : 1 ≤ ‖a.wave‖)
    (ho : Focus.Outside (s*6) (Relocate.moved 0 a.f)) :
    ∃ C, Data u v L (vector j a) C := by
  revert u v
  rw [Scalar.position hs,smul_zero]
  intro u v
  obtain ⟨A,hA,he⟩ := Cross.bound a Δ
  obtain ⟨C,hC⟩ := disk hΔ g h (by positivity : 0 < s*6) hA 0
  rw [vector,map_smul]
  exact ⟨C,scale (hC 0 (by simp) a he ho u v) _
    ((abs_of_nonneg (by positivity : 0 ≤ ‖a.wave‖⁻¹)).trans_le (inv_le_one_of_one_le₀ ha))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
