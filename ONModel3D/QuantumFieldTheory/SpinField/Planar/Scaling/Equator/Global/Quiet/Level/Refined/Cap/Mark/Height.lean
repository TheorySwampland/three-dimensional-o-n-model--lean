module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! Nearby translated arc sources have one common positive time margin. -/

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

theorem height (h : b.Good θ) (d : Scalar.Law Q c Δ) (w : ℂ) (hs : 0 < s) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝 θ, ∀ x, (Arc.point b d w t).f x ≠ 0 → 4*(s*R) ≤ x 0 := by
  have hh : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ tsupport ⇑b.f, ε < (tiltMatrix θ *ᵥ x) 0 := by
    rcases (tsupport ⇑b.f).eq_empty_or_nonempty with he|he
    · exact ⟨1,one_pos,by simp [he]⟩
    obtain ⟨x,hx,hm⟩ := b.support.exists_isMinOn he
      (show Continuous (fun x : Point 2 => (tiltMatrix θ *ᵥ x) 0) by
        simp only [tiltMatrix_zero]; fun_prop).continuousOn
    exact ⟨_,half_pos (h _ hx),fun y hy => (half_lt_self (h _ hx)).trans_le (hm hy)⟩
  obtain ⟨ε,hε,he⟩ := hh
  have ha : ∀ᶠ t in 𝓝 θ, ∀ x ∈ tsupport ⇑b.f, ε < (tiltMatrix t *ᵥ x) 0 := by
    refine IsCompact.eventually_forall_of_forall_eventually b.support ?_
    intro x hx
    have hc : Continuous (fun z : ℝ × Point 2 => (tiltMatrix z.1 *ᵥ z.2) 0) := by
      simp only [tiltMatrix_zero]; fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (he x hx))
  refine ⟨ε/4/s,by positivity,?_⟩
  filter_upwards [Arc.near h,ha] with t ht hh x hx
  rw [Arc.point_eq ht] at hx
  have hz := (b.turn d.tilts ht).shifted_support (subset_closure hx)
  have hv := hh _ (b.rotated_support (θ := t) hz)
  rw [tiltMatrix_tilt,add_neg_cancel,tiltMatrix_id,Matrix.one_mulVec] at hv
  change ε < x 0 + 0 at hv
  rw [mul_div_cancel₀ _ hs.ne']
  linarith only [hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
