module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Reading
import Mathlib.Tactic.Positivity

/-! The matched quarter row determines all perturbed compact values by continuation. -/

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

local notation "P" => M (ball 0 6)

theorem unique (hc : Cross.Full g.half) (hs : 0 < s)
    {u : Cyclic P G.vacuum} {v : Cyclic (P).commutant G.vacuum}
    (hr : ∀ z ∈ generators j c, polar (standard u v) z ∈ L)
    {F J : H → ℝ} (hF : Quest.Value u v L F x) (hJ : Quest.Value u v L J x)
    (hα : ‖α‖ ≤ 1/2) (hf : Arc.Regular j d (F ∘ trial G.vacuum α))
    (hj : Arc.Regular j d (J ∘ trial G.vacuum α)) (a : Test Q c) :
    F (trial G.vacuum α (vector j a)) = J (trial G.vacuum α (vector j a)) := by
  have hΩ : ‖G.vacuum‖ = 1 := by rw [← g.unit,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  have hK : G.vacuum ∈ L := Scalar.basic ⟨Scalar.empty Q c,by simp only [Scalar.empty_wave,g.unit]⟩
  obtain ⟨b,w,hb,he,ho⟩ := Arc.route j a d (show 0 < s*6 by positivity)
  let Z := trial G.vacuum α ∘ path j b d w
  have hz : ∀ᶠ θ in 𝓝[>] (0:ℝ), ((F ∘ Z) - (J ∘ Z)) θ = 0 := by
    filter_upwards [ho] with θ hθ
    let e := Arc.point b d w θ
    have hh := Arc.one hν hS hp hQ hn d hΔ e
    obtain ⟨_,hh'⟩ := remote hΔ g hc hs u v e hh hθ
    obtain ⟨z,hz,ht⟩ := trial_matches hK (fun _ => invariant hr) hh' α
    have h₀ : ‖vector j e‖ = 1 := by
      have hl := zero_lt_one.trans_le hh
      rw [vector,j.norm_map,norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_pos.mpr hl).le,
        inv_mul_cancel₀ hl.ne']
    have hu := norm_direction (norm_pos_iff.mp
      ((show (0:ℝ)<1/2 by norm_num).trans_le (lower hΩ h₀ hα)))
    exact sub_eq_zero.mpr (Complex.ofReal_injective ((hF _ _ ht hu hz).symm.trans
      (hJ _ _ ht hu hz)))
  have hh := Difference.through (fun θ hθ => (hf b hb w θ hθ).sub (hj b hb w θ hθ))
    (half_pos pi_pos) hz
  simp only [Pi.sub_apply,Function.comp_apply,he] at hh
  exact sub_eq_zero.mp hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
